use proc_macro::TokenStream;
use quote::quote;
use syn::{
    Expr, ItemFn, Lit, LitStr, MetaNameValue, Token,
    parse::{Parse, ParseStream},
    parse_macro_input,
    punctuated::Punctuated,
};

#[derive(Default)]
struct Options {
    id: Option<Expr>,
    symbol: Option<LitStr>,
}

impl Parse for Options {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let mut options = Self::default();
        for arg in Punctuated::<MetaNameValue, Token![,]>::parse_terminated(input)? {
            if arg.path.is_ident("id") && options.id.is_none() {
                options.id = Some(arg.value);
            } else if arg.path.is_ident("symbol") && options.symbol.is_none() {
                let Expr::Lit(value) = arg.value else {
                    return Err(syn::Error::new_spanned(arg.value, "expected a symbol string"));
                };
                let Lit::Str(symbol) = value.lit else {
                    return Err(syn::Error::new_spanned(value, "expected a symbol string"));
                };
                options.symbol = Some(symbol);
            } else {
                return Err(syn::Error::new_spanned(arg.path, "unknown or repeated component option"));
            }
        }
        Ok(options)
    }
}

/// Marks a component constructor and exposes its symbolic ID to registries.
#[proc_macro_attribute]
pub fn component(options: TokenStream, item: TokenStream) -> TokenStream {
    let options = parse_macro_input!(options as Options);
    let function = parse_macro_input!(item as ItemFn);
    let name = &function.sig.ident;
    let visibility = &function.vis;
    let symbol = options.symbol.unwrap_or_else(|| LitStr::new(&name.to_string(), name.span()));
    let pin = match options.id {
        Some(id) => quote!(::core::option::Option::Some(#id)),
        None => quote!(::core::option::Option::None),
    };
    quote! {
        #function

        #[doc(hidden)]
        #visibility mod #name {
            pub const ID: &'static str = module_path!();
            pub const SYMBOL: &'static str = #symbol;
            pub const PINNED_ID: ::core::option::Option<usize> = {
                #[allow(unused_imports)]
                use super::*;
                #pin
            };
        }
    }.into()
}
