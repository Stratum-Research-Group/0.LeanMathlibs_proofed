import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.PowerSeriesLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.BlowupRestrictionIso
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.StalkIdealOpenImmersion
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalLift
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupFlatBaseChange
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.TraceAndResidualIdeal

section

variable {B : Type u} [CommRing B]

def residualIdeal (J : Ideal B) (g : B) : Ideal B := (Ideal.span {g}).colon (J : Set B)

def traceIdeal (J : Ideal B) (g : B) : Ideal B := (J * residualIdeal J g).colon (Ideal.span {g} : Set B)

theorem mul_residualIdeal_le_span (J : Ideal B) (g : B) : J * residualIdeal J g ≤ Ideal.span {g} := by
  refine Ideal.mul_le.mpr fun a ha k hk => ?_
  have h := (Submodule.mem_colon.mp hk) a ha
  rw [smul_eq_mul] at h
  rwa [mul_comm]

theorem mul_residualIdeal_eq (J : Ideal B) (g : B) : J * residualIdeal J g = Ideal.span {g} * traceIdeal J g := by
  refine le_antisymm (fun y hy => ?_) (Ideal.mul_le.mpr fun a ha t ht => ?_)
  · obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp (mul_residualIdeal_le_span J g hy)
    have ht : t ∈ traceIdeal J g := Submodule.mem_colon.mpr fun p hp => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hp
      have h := Ideal.mul_mem_left (J * residualIdeal J g) r hy
      rw [smul_eq_mul, mul_left_comm]
      exact h
    rw [mul_comm t g]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self g) ht
  · have h := (Submodule.mem_colon.mp ht) a ha
    rw [smul_eq_mul] at h
    rw [mul_comm a t]
    exact h

theorem exists_mul_mem_span_of_map_le_span {O : Type u} [CommRing O] [Algebra B O] (M : Submonoid B) [IsLocalization M O]
    (J : Ideal B) (x : B) (hJ : J.map (algebraMap B O) ≤ Ideal.span {algebraMap B O x}) (hfg : J.FG) :
    ∃ m ∈ M, ∀ y ∈ J, m * y ∈ Ideal.span {x} := by
  classical
  have one : ∀ y ∈ J, ∃ m ∈ M, m * y ∈ Ideal.span {x} := by
    intro y hy
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hJ (Ideal.mem_map_of_mem _ hy))
    obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.mk'_surjective M c
    simp only at hat
    subst hat
    have h2 : algebraMap B O (a * x) = algebraMap B O (y * t) := by
      rw [map_mul, map_mul, ← hc, mul_right_comm, IsLocalization.mk'_spec]
    obtain ⟨c', hc'⟩ := (IsLocalization.eq_iff_exists M O).mp h2
    refine ⟨c' * t, M.mul_mem c'.2 t.2, Ideal.mem_span_singleton'.mpr ⟨c' * a, ?_⟩⟩
    linear_combination hc'
  have fin : ∀ F : Finset B, (↑F : Set B) ⊆ J → ∃ m ∈ M, ∀ y ∈ F, m * y ∈ Ideal.span {x} := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; exact ⟨1, M.one_mem, by simp⟩
    | insert y F hy ih =>
      intro hF
      obtain ⟨m₁, hm₁, h₁⟩ := ih (fun z hz => hF (Finset.mem_insert_of_mem hz))
      obtain ⟨m₂, hm₂, h₂⟩ := one y (hF (Finset.mem_insert_self y F))
      refine ⟨m₁ * m₂, M.mul_mem hm₁ hm₂, fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [mul_assoc]; exact Ideal.mul_mem_left _ _ h₂
      · rw [mul_comm m₁, mul_assoc]; exact Ideal.mul_mem_left _ _ (h₁ z hz)
  obtain ⟨S, hS⟩ := hfg
  obtain ⟨m, hm, h⟩ := fin S (by rw [← hS]; exact Submodule.subset_span)
  refine ⟨m, hm, fun z hz => ?_⟩
  rw [← hS] at hz
  induction hz using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact Ideal.add_mem _ ha hb
  | smul r a _ ha => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ ha

theorem exists_mem_traceIdeal_isUnit_algebraMap [IsDomain B] [IsNoetherianRing B] {O : Type u} [CommRing O] [Algebra B O]
    (p : Ideal B) [p.IsPrime] [IsLocalization.AtPrime O p] (J : Ideal B) (g : B) (hg : g ∈ J)
    (f : O) (hf : f ∈ nonZeroDivisors O) (hJ : J.map (algebraMap B O) = Ideal.span {f}) :
    ∃ s ∈ traceIdeal J g, IsUnit (algebraMap B O s) := by
  have : IsLocalRing O := IsLocalization.AtPrime.isLocalRing O p
  have hfJ : f ∈ J.map (algebraMap B O) := hJ ▸ Ideal.mem_span_singleton_self f
  obtain ⟨⟨⟨x, hxJ⟩, m⟩, hxm⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl O).mp hfJ
  simp only at hxm
  have hmu : IsUnit (algebraMap B O m) := IsLocalization.map_units O m
  have hxn : algebraMap B O x ∈ nonZeroDivisors O :=
    hxm ▸ Submonoid.mul_mem _ hf hmu.mem_nonZeroDivisors
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hxn
    exact zero_notMem_nonZeroDivisors hxn
  have hspan : J.map (algebraMap B O) ≤ Ideal.span {algebraMap B O x} := by
    rw [hJ, Ideal.span_singleton_le_span_singleton]
    exact ⟨↑hmu.unit⁻¹, by rw [← hxm, mul_assoc, hmu.mul_val_inv, mul_one]⟩
  obtain ⟨s, hs, hsJ⟩ := exists_mul_mem_span_of_map_le_span p.primeCompl J x hspan (IsNoetherian.noetherian J)
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (hsJ g hg)
  have hwK : w ∈ residualIdeal J g := Submodule.mem_colon.mpr fun y hy => by
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp (hsJ y hy)
    have h1 : x * (w * y) = x * (v * g) := by linear_combination y * hw - g * hv
    rw [smul_eq_mul, mul_left_cancel₀ hx0 h1]
    exact Ideal.mem_span_singleton'.mpr ⟨v, rfl⟩
  have hstr : s ∈ traceIdeal J g := Submodule.mem_colon.mpr fun q hq => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hq
    have h1 : s • (r * g) = r * (x * w) := by rw [smul_eq_mul]; linear_combination (-r) * hw
    rw [h1]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hxJ hwK)
  exact ⟨s, hstr, IsLocalization.map_units O (⟨s, hs⟩ : p.primeCompl)⟩

end

section

open Scheme.IdealSheafData

theorem isInvertibleAt_comap {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] (a : X.IdealSheafData) (y : Y)
    (h : IsInvertibleAt a (f.base y)) : IsInvertibleAt (a.comap f) y := by
  unfold IsInvertibleAt IsInvertibleIdeal at h ⊢
  obtain ⟨t, ht, he⟩ := h
  refine ⟨(f.stalkMap y).hom t, Desingularization.Blowup.map_mem_nonZeroDivisors_of_iso (asIso (f.stalkMap y)) ht, ?_⟩
  rw [Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkVanishingIdeal.stalkIdeal_comap, he, Ideal.map_span, Set.image_singleton]

theorem exists_mem_traceIdeal_mem_basicOpen {Y : Scheme.{u}} [IsAffine Y] [IsDomain Γ(Y, ⊤)] [IsNoetherianRing Γ(Y, ⊤)]
    (J : Y.IdealSheafData) (g : Γ(Y, ⊤)) (hg : g ∈ J.ideal ⟨⊤, isAffineOpen_top Y⟩) (y : Y) (h : IsInvertibleAt J y) :
    ∃ s ∈ traceIdeal (J.ideal ⟨⊤, isAffineOpen_top Y⟩) g, y ∈ Y.basicOpen s := by
  unfold IsInvertibleAt IsInvertibleIdeal at h
  obtain ⟨f, hf, he⟩ := h
  have hU := isAffineOpen_top Y
  let x : (⊤ : Y.Opens) := ⟨y, trivial⟩
  letI : Algebra Γ(Y, ⊤) (Y.presheaf.stalk y) := (Y.presheaf.germ ⊤ y trivial).hom.toAlgebra
  have hloc : IsLocalization.AtPrime (Y.presheaf.stalk y) (hU.primeIdealOf x).asIdeal :=
    hU.isLocalization_stalk x
  rw [Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkVanishingIdeal.stalkIdeal_eq_map_germ J y ⟨⊤, hU⟩ trivial] at he
  obtain ⟨s, hs, hu⟩ := exists_mem_traceIdeal_isUnit_algebraMap (O := Y.presheaf.stalk y) (hU.primeIdealOf x).asIdeal
    (J.ideal ⟨⊤, hU⟩) g hg f hf he
  exact ⟨s, hs, (Y.mem_basicOpen s y trivial).mpr hu⟩

theorem not_mem_support_ofIdealTop_of_mem_basicOpen {Y : Scheme.{u}} [IsAffine Y] (Tr : Ideal Γ(Y, ⊤)) (s : Γ(Y, ⊤)) (hs : s ∈ Tr)
    (y : Y) (hy : y ∈ Y.basicOpen s) : y ∉ (ofIdealTop Tr).support := by
  rw [mem_support_iff_of_mem (U := ⟨⊤, isAffineOpen_top Y⟩) trivial, ofIdealTop_ideal_top,
    Scheme.mem_zeroLocus_iff]
  exact fun h => h s hs hy

theorem support_map_subset {X : Scheme.{u}} (U : X.Opens) [QuasiCompact U.ι] (b : U.toScheme.IdealSheafData)
    (T : Set X) (hT : IsClosed T) (h : ∀ y : U.toScheme, U.ι.base y ∉ T → y ∉ b.support) :
    ((b.map U.ι).support : Set X) ⊆ T := by
  rw [support_map, TopologicalSpace.Closeds.coe_closure]
  refine closure_minimal ?_ hT
  rintro _ ⟨y, hy, rfl⟩
  by_contra hn
  exact h y hn hy

theorem support_prod_subset {X : Scheme.{u}} {ι : Type*} (s : Finset ι) (F : ι → X.IdealSheafData) (T : Set X)
    (h : ∀ i ∈ s, ((F i).support : Set X) ⊆ T) : ((∏ i ∈ s, F i).support : Set X) ⊆ T := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, show (1 : X.IdealSheafData) = ⊤ from rfl, support_top,
      TopologicalSpace.Closeds.coe_bot]
    exact Set.empty_subset T
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, support_mul, TopologicalSpace.Closeds.coe_sup]
    exact Set.union_subset (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem isLocallyGeneratedByNonZeroDivisor_mul {Y : Scheme.{u}} {I J : Y.IdealSheafData} (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I)
    (hJ : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor J) : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (I * J) :=
  Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_mul hI hJ

theorem isLocallyGeneratedByNonZeroDivisor_right_of_mul {Y : Scheme.{u}} {I J : Y.IdealSheafData} (h : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (I * J)) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor J :=
  Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_right_of_mul h

theorem isLocallyGeneratedByNonZeroDivisor_of_prod_of_mem {Y : Scheme.{u}} {ι : Type*} (s : Finset ι) (F : ι → Y.IdealSheafData)
    (h : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (∏ i ∈ s, F i)) {i : ι} (hi : i ∈ s) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (F i) := by
  classical
  rw [← Finset.prod_erase_mul s F hi] at h
  exact isLocallyGeneratedByNonZeroDivisor_right_of_mul h

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.TraceAndResidualIdeal
