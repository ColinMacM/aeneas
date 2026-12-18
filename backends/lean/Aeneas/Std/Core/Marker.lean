module
public import Aeneas.Std.Core.Cmp
public import Aeneas.Std.Core.Core
public import Aeneas.Std.Core.Fmt
public section

namespace Aeneas.Std

/-- A zero-field marker has one value, independently of the marked type. -/
@[expose, reducible, rust_type "core::marker::PhantomData"]
def core.marker.PhantomData (_ : Type _) := Unit

@[expose, simp, rust_fun
  "core::marker::{core::clone::Clone<core::marker::PhantomData<@T>>}::clone"]
def core.marker.ClonePhantomData.clone {T : Type _} (x : core.marker.PhantomData T) :
    Result (core.marker.PhantomData T) := .ok x

@[expose, reducible, rust_trait_impl "core::clone::Clone<core::marker::PhantomData<@T>>"]
def core.marker.ClonePhantomData (T : Type _) : core.clone.Clone (core.marker.PhantomData T) where
  clone := core.marker.ClonePhantomData.clone (T := T)

@[expose, simp, rust_fun
  "core::marker::{core::cmp::PartialEq<core::marker::PhantomData<@T>, core::marker::PhantomData<@T>>}::eq"]
def core.marker.PartialEqPhantomData.eq {T : Type _} (_ _ : core.marker.PhantomData T) :
    Result Bool := .ok true

@[expose, reducible, rust_trait_impl
  "core::cmp::PartialEq<core::marker::PhantomData<@T>, core::marker::PhantomData<@T>>"]
def core.marker.PartialEqPhantomData (T : Type _) :
    core.cmp.PartialEq (core.marker.PhantomData T) (core.marker.PhantomData T) where
  eq := core.marker.PartialEqPhantomData.eq (T := T)

@[expose, rust_fun "core::fmt::{core::fmt::Debug<core::marker::PhantomData<@T>>}::fmt"]
def core.marker.DebugPhantomData.fmt {T : Type _} (_ : core.marker.PhantomData T)
    (fmt : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  fmt.write_fmt core.fmt.FormatArgs.debugPhantomData

@[expose, reducible, rust_trait_impl "core::fmt::Debug<core::marker::PhantomData<@T>>"]
def core.marker.DebugPhantomData (T : Type _) : core.fmt.Debug (core.marker.PhantomData T) where
  fmt := core.marker.DebugPhantomData.fmt (T := T)

@[rust_trait "core::marker::StructuralPartialEq"]
structure core.marker.StructuralPartialEq (Self : Type _) where

@[rust_trait "core::marker::Freeze"]
structure core.marker.Freeze (Self : Type _) where

end Aeneas.Std
