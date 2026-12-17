import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.NagataFiniteType
open scoped nonZeroDivisors

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.FiniteIntegralClosureOfFiniteType

def Twist {R : Type u} [CommRing R] (_f : R →+* R) (M : Type u) : Type u := M

instance instAddCommGroupTwist {R : Type u} [CommRing R] (f : R →+* R) (M : Type u) [AddCommGroup M] :
    AddCommGroup (Twist f M) :=
  ‹AddCommGroup M›

noncomputable instance instModuleTwist {R : Type u} [CommRing R] (f : R →+* R) (M : Type u) [AddCommGroup M]
    [Module R M] : Module R (Twist f M) :=
  (Module.compHom M f : Module R M)

theorem twist_smul {R : Type u} [CommRing R] (f : R →+* R) {M : Type u} [AddCommGroup M] [Module R M]
    (r : R) (x : Twist f M) : r • x = (f r • (@id M x) : M) := rfl

theorem finite_twist_self {R : Type u} [CommRing R] (f : R →+* R) (hf : f.Finite) : Module.Finite R (Twist f R) := by
  unfold RingHom.Finite at hf
  exact hf

def toTwist {R : Type u} [CommRing R] (f : R →+* R) {M : Type u} (x : M) : Twist f M := x

def ofTwist {R : Type u} [CommRing R] (f : R →+* R) {M : Type u} (x : Twist f M) : M := x

theorem toTwist_add {R : Type u} [CommRing R] (f : R →+* R) {M : Type u} [AddCommGroup M] (x y : M) :
    toTwist f (x + y) = toTwist f x + toTwist f y := rfl

theorem toTwist_zero {R : Type u} [CommRing R] (f : R →+* R) {M : Type u} [AddCommGroup M] :
    toTwist f (0 : M) = 0 := rfl

theorem smul_toTwist {R : Type u} [CommRing R] (f : R →+* R) {M : Type u} [AddCommGroup M] [Module R M]
    (r : R) (x : M) : r • toTwist f x = toTwist f (f r • x) := rfl

theorem fg_of_semilinear_injective {R M : Type u} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    (f : R →+* R) (hf : f.Finite) (Φ : M →+ M) (hΦ : Function.Injective Φ)
    (hsm : ∀ (r : R) (x : M), Φ (r • x) = f r • Φ x)
    (C G : Submodule R M) (hG : G.FG) (hC : ∀ x ∈ C, Φ x ∈ G) : C.FG := by
  classical
  obtain ⟨S, hS⟩ := hG
  obtain ⟨T, hT⟩ := (finite_twist_self f hf).fg_top
  let P : Set (Twist f M) := Set.image2 (fun (t : Twist f R) (s : M) => toTwist f ((ofTwist f t) • s))
    (T : Set (Twist f R)) (S : Set M)
  have hPfin : P.Finite := (T.finite_toSet.image2 _ S.finite_toSet)
  let W : Submodule R (Twist f M) := Submodule.span R P
  have hbase : ∀ (r : Twist f R), ∀ s ∈ (S : Set M), toTwist f ((ofTwist f r) • s) ∈ W := by
    intro r s hs
    have hr : r ∈ Submodule.span R (T : Set (Twist f R)) := hT ▸ Submodule.mem_top
    induction hr using Submodule.span_induction with
    | mem t ht => exact Submodule.subset_span ⟨t, ht, s, hs, rfl⟩
    | zero =>
      have : toTwist f ((ofTwist f (0 : Twist f R)) • s) = 0 := by
        show toTwist f ((0 : R) • s) = 0
        rw [zero_smul]; rfl
      rw [this]; exact W.zero_mem
    | add x y _ _ hx hy =>
      have : toTwist f ((ofTwist f (x + y)) • s) = toTwist f ((ofTwist f x) • s) + toTwist f ((ofTwist f y) • s) := by
        show toTwist f ((ofTwist f x + ofTwist f y) • s) = _
        rw [add_smul]; rfl
      rw [this]; exact W.add_mem hx hy
    | smul c x _ hx =>
      have : toTwist f ((ofTwist f (c • x)) • s) = c • toTwist f ((ofTwist f x) • s) := by
        rw [smul_toTwist]
        show toTwist f ((f c * ofTwist f x) • s) = _
        rw [mul_smul]
      rw [this]; exact W.smul_mem c hx
  have hGW : ∀ x ∈ G, toTwist f x ∈ W := by
    intro x hx
    rw [← hS] at hx
    suffices h : ∀ r : R, toTwist f (r • x) ∈ W by simpa using h 1
    induction hx using Submodule.span_induction with
    | mem s hs => exact fun r => hbase (toTwist f r) s hs
    | zero => intro r; rw [smul_zero, toTwist_zero]; exact W.zero_mem
    | add x y _ _ hx hy =>
      intro r; rw [smul_add, toTwist_add]; exact W.add_mem (hx r) (hy r)
    | smul a x _ hx =>
      intro r; rw [← mul_smul]; exact hx _
  let Φl : M →ₗ[R] Twist f M :=
    { toFun := fun x => toTwist f (Φ x)
      map_add' := fun x y => by rw [Φ.map_add]; rfl
      map_smul' := fun r x => by rw [hsm]; rfl }
  have hNW : IsNoetherian R W := isNoetherian_span_of_finite R hPfin
  let g : C →ₗ[R] W := (Φl.comp C.subtype).codRestrict W (fun x => hGW _ (hC x.1 x.2))
  have hg : Function.Injective g := by
    intro x y hxy
    have : Φ x.1 = Φ y.1 := congrArg (fun z : W => ofTwist f z.1) hxy
    exact Subtype.ext (hΦ this)
  have : IsNoetherian R C := isNoetherian_of_injective g hg
  exact Module.Finite.iff_fg.mp inferInstance

theorem iterateFrobenius_finite {R : Type u} [CommRing R] (p : ℕ) [ExpChar R p]
    (hfr : (frobenius R p).Finite) : ∀ e : ℕ, (iterateFrobenius R p e).Finite
  | 0 => by
    have : iterateFrobenius R p 0 = RingHom.id R := by ext x; simp
    rw [this]; exact RingHom.Finite.id R
  | e + 1 => by
    have : iterateFrobenius R p (e + 1) = (frobenius R p).comp (iterateFrobenius R p e) := by
      ext x; simp [iterateFrobenius_def, frobenius_def, pow_succ, pow_mul]
    rw [this]; exact hfr.comp (iterateFrobenius_finite p hfr e)

attribute [local instance] FractionRing.liftAlgebra in
theorem isJapaneseOfFrobeniusFinite : IsJapaneseOfFrobeniusFinite.{u} := by
  intro p _ R _ _ _ _ _ hfr E _ _ _ hinj hfin
  have : FaithfulSMul R E := (faithfulSMul_iff_algebraMap_injective R E).mpr hinj
  let K := FractionRing R
  let L := FractionRing E
  have : FiniteDimensional K L := .of_isLocalization R E R⁰
  have : CharP E p := charP_of_injective_algebraMap hinj p
  have : CharP L p := charP_of_injective_algebraMap (IsFractionRing.injective E L) p
  have : CharP K p := charP_of_injective_algebraMap (IsFractionRing.injective R K) p
  let Ls := separableClosure K L
  letI : Algebra K Ls := Ls.toSubalgebra.algebra
  have : IsPurelyInseparable Ls L := separableClosure.isPurelyInseparable K L
  have : ExpChar Ls p := inferInstance
  let e := IsPurelyInseparable.exponent Ls L
  have hexp : ∀ a : L, a ^ p ^ e ∈ (algebraMap Ls L).range := fun a =>
    IsPurelyInseparable.exponent_def' Ls p a
  let Cs := integralClosure R Ls
  have : Algebra.IsSeparable K Ls := separableClosure.isSeparable K L
  have : Module.Finite R Cs := IsIntegralClosure.finite R K Ls Cs
  have : IsScalarTower R Ls L := IsScalarTower.of_algebraMap_eq fun r =>
    rfl
  let ι : Ls →ₐ[R] L := IsScalarTower.toAlgHom R Ls L
  let G : Submodule R L := Submodule.map (ι.toLinearMap.comp Cs.val.toLinearMap) ⊤
  have hG : G.FG := Submodule.FG.map _ Module.Finite.fg_top
  let C : Submodule R L := Subalgebra.toSubmodule ((integralClosure E L).restrictScalars R)
  let Φ : L →+ L := (iterateFrobenius L p e).toAddMonoidHom
  have hΦ : Function.Injective Φ := (iterateFrobenius L p e).injective
  have hsm : ∀ (r : R) (x : L), Φ (r • x) = iterateFrobenius R p e r • Φ x := by
    intro r x
    simp only [Φ, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, iterateFrobenius_def,
      Algebra.smul_def, mul_pow, map_pow]
  have hC : ∀ x ∈ C, Φ x ∈ G := by
    intro x hx
    have hxE : IsIntegral E x := hx
    have hxR : IsIntegral R x := isIntegral_trans (R := R) x hxE
    obtain ⟨y, hy⟩ := hexp x
    have hyR : IsIntegral R y := by
      have h1 : IsIntegral R (ι y) := by
        change IsIntegral R (algebraMap Ls L y)
        rw [hy]; exact hxR.pow _
      exact (isIntegral_algHom_iff ι (algebraMap Ls L).injective).mp h1
    refine ⟨⟨y, hyR⟩, trivial, ?_⟩
    change algebraMap Ls L y = x ^ p ^ e
    exact hy
  have hCfg := fg_of_semilinear_injective (iterateFrobenius R p e) (iterateFrobenius_finite p hfr e) Φ hΦ hsm C G hG hC
  have : Module.Finite R (integralClosure E L) := Module.Finite.iff_fg.mpr hCfg
  exact Module.Finite.of_restrictScalars_finite R E _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.FiniteIntegralClosureOfFiniteType
