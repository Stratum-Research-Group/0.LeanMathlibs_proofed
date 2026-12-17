import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartBaseChange
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes.SmoothRestriction

open Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallPresentations TensorProduct

noncomputable section

def restrictMap {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] (Ψ : K →ₐ[k] L)
    (A : Subalgebra k K) (A' : Subalgebra k L) (h : ∀ a ∈ A, Ψ a ∈ A') : A →+* A' :=
  RingHom.codRestrict ((Ψ : K →+* L).comp (algebraMap A K)) A' (fun a => h a a.2)

@[simp] theorem restrictMap_apply {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    (Ψ : K →ₐ[k] L) (A : Subalgebra k K) (A' : Subalgebra k L) (h : ∀ a ∈ A, Ψ a ∈ A') (a : A) :
    (restrictMap Ψ A A' h a : L) = Ψ a := rfl

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem algebraMap_away_injective (s : K) (hs : s ≠ 0) : Function.Injective (algebraMap K (Localization.Away s)) :=
  IsLocalization.injective (Localization.Away s) (powers_le_nonZeroDivisors_of_noZeroDivisors hs)

theorem algebraMap_away_surjective (s : K) (hs : s ≠ 0) : Function.Surjective (algebraMap K (Localization.Away s)) := by
  intro y
  obtain ⟨⟨x, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) y
  refine ⟨x / m, ?_⟩
  show _ = IsLocalization.mk' _ x m
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, div_mul_cancel₀]
  obtain ⟨n, hn⟩ := m.2
  rw [← hn]
  exact pow_ne_zero _ hs

theorem invSelf_eq_algebraMap_inv (s : K) (hs : s ≠ 0) :
    IsLocalization.Away.invSelf (S := Localization.Away s) s = algebraMap K (Localization.Away s) s⁻¹ := by
  have h1 := IsLocalization.Away.mul_invSelf (S := Localization.Away s) s
  calc IsLocalization.Away.invSelf (S := Localization.Away s) s
      = algebraMap K (Localization.Away s) (s⁻¹ * s) * IsLocalization.Away.invSelf (S := Localization.Away s) s := by
        rw [inv_mul_cancel₀ hs, map_one, one_mul]
    _ = algebraMap K (Localization.Away s) s⁻¹ := by rw [map_mul, mul_assoc, h1, mul_one]

theorem mem_normalize_iff (C : Subalgebra k K) (x : K) : x ∈ Desingularization.LogRegularModels.normalization C ↔ IsIntegral C x := by
  constructor
  · intro hx
    have : Desingularization.LogRegularModels.normalization C ≤ (integralClosure C K).restrictScalars k := Algebra.adjoin_le (fun z hz => hz)
    exact this hx
  · intro hx
    exact Algebra.subset_adjoin hx

abbrev adjoinQuotients (A : Subalgebra k K) (S : Set K) (s : K) : Subalgebra k K :=
  Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' S)

theorem div_mem_adjoinQuotients_of_span (A : Subalgebra k K) (S : Set K) (s : K) (𝔟 : Ideal A)
    (h2 : 𝔟 ≤ Ideal.span {a : A | (a : K) ∈ S}) : ∀ g ∈ 𝔟, (g : K) / s ∈ adjoinQuotients A S s := by
  have key : ∀ g ∈ Ideal.span {a : A | (a : K) ∈ S}, (g : K) / s ∈ adjoinQuotients A S s := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [show ((x + y : A) : K) = x + y from rfl, add_div]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [smul_eq_mul, show ((a * x : A) : K) = a * x from rfl, mul_div_assoc]
      exact mul_mem (Algebra.subset_adjoin (Or.inl a.2)) hx
  intro g hg
  exact key g (h2 hg)

theorem mem_normalizedBlowupChart_iff (A : Subalgebra k K) (S : Set K) (s : K) (sA : A) (hsA : (sA : K) = s) (hs0 : s ≠ 0)
    (𝔟 : Ideal A) (h1 : ∀ x ∈ S, ∃ g ∈ 𝔟, (g : K) = x) (h2 : ∀ g ∈ 𝔟, (g : K) / s ∈ adjoinQuotients A S s) (x : K) :
    algebraMap K (Localization.Away (algebraMap A K sA)) x ∈ Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 sA ↔
      x ∈ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s := by
  subst hsA
  set s : K := (sA : K)
  have hsA' : algebraMap A K sA = s := rfl
  set Loc := Localization.Away (algebraMap A K sA)
  set G : Set Loc := {x | ∃ g ∈ 𝔟, x = algebraMap A Loc g *
    IsLocalization.Away.invSelf (algebraMap A K sA)}
  set R1 : Subalgebra A Loc := Algebra.adjoin A G
  set C := adjoinQuotients A S s
  have inv_e : IsLocalization.Away.invSelf (S := Loc) (algebraMap A K sA) = algebraMap K Loc s⁻¹ :=
    invSelf_eq_algebraMap_inv (K := K) s hs0
  have algA : ∀ a : A, algebraMap A Loc a = algebraMap K Loc (a : K) := fun a =>
    IsScalarTower.algebraMap_apply A K Loc a
  have hinj := algebraMap_away_injective (K := K) s hs0
  have hsurj := algebraMap_away_surjective (K := K) s hs0
  let E : K ≃+* Loc := RingEquiv.ofBijective (algebraMap K Loc) ⟨hinj, hsurj⟩
  have hE : ∀ z, E z = algebraMap K Loc z := fun _ => rfl
  have hCR : ∀ c ∈ C, algebraMap K Loc c ∈ R1 := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | ⟨y, hy, rfl⟩
      · rw [show y = ((⟨y, hy⟩ : A) : K) from rfl, ← algA]
        exact Subalgebra.algebraMap_mem _ _
      · obtain ⟨g, hg, rfl⟩ := h1 y hy
        refine Algebra.subset_adjoin ⟨g, hg, ?_⟩
        rw [algA, inv_e, ← map_mul]
        simp only [div_eq_mul_inv]
    | algebraMap r =>
      rw [show algebraMap k K r = ((algebraMap k A r : A) : K) from rfl, ← algA]
      exact Subalgebra.algebraMap_mem _ _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
  have hRC : ∀ r ∈ R1, E.symm r ∈ C := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨g, hg, rfl⟩ := hy
      have : algebraMap A Loc g * IsLocalization.Away.invSelf (algebraMap A K sA) = E ((g : K) / s) := by
        rw [hE, algA, inv_e, ← map_mul, div_eq_mul_inv]
      rw [this, RingEquiv.symm_apply_apply]
      exact h2 g hg
    | algebraMap a =>
      rw [algA, ← hE, RingEquiv.symm_apply_apply]
      exact Algebra.subset_adjoin (Or.inl a.2)
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
  rw [Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart, Subalgebra.mem_restrictScalars, mem_integralClosure_iff, Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart, mem_normalize_iff]
  constructor
  · intro hx
    let φ : R1 →+* C := RingHom.codRestrict ((E.symm : Loc →+* K).comp (algebraMap R1 Loc)) C (fun r => hRC r r.2)
    have h := IsIntegral.map_of_comp_eq φ (E.symm : Loc →+* K) (RingHom.ext fun r => rfl) hx
    rwa [show (E.symm : Loc →+* K) (algebraMap K Loc x) = x from E.symm_apply_apply x] at h
  · intro hx
    let φ : C →+* R1 := RingHom.codRestrict ((algebraMap K Loc).comp (algebraMap C K)) R1 (fun c => hCR c c.2)
    exact IsIntegral.map_of_comp_eq φ (algebraMap K Loc) (RingHom.ext fun c => rfl) hx

end

section

variable {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]

theorem normalizedBlowupChart_restrict_smooth (Ψ : K →ₐ[k] L) {A : Subalgebra k K} {A' : Subalgebra k L} (hFG : A.FG) (hA : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A)
    (hA' : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A')
    (hAA' : ∀ a ∈ A, Ψ a ∈ A') (hsm : (restrictMap Ψ A A' hAA').Smooth) {S : Set K} (hS : S ⊆ A) {s : K} (hs : s ∈ A)
    (hs0 : s ≠ 0) :
    ∃ h : ∀ x ∈ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s, Ψ x ∈ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A' (Ψ '' S) (Ψ s), (restrictMap Ψ _ _ h).Smooth := by
  letI : Algebra A A' := (restrictMap Ψ A A' hAA').toAlgebra
  haveI : IsScalarTower k A A' := IsScalarTower.of_algebraMap_eq (fun r => by
    apply Subtype.ext
    exact (Ψ.commutes r).symm)
  haveI : Algebra.Smooth A A' := hsm
  haveI : IsFractionRing A K := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isFractionRing_of_spansFractionField hA
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hFG
  haveI : IsFractionRing A' L := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isFractionRing_of_spansFractionField hA'
  let sA : A := ⟨s, hs⟩
  let 𝔟 : Ideal A := Ideal.span {a : A | (a : K) ∈ S}
  obtain ⟨Φ, hΦ⟩ := Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart_smooth_base_change k A K A' L (Ψ : K →+* L) (RingHom.ext fun a => rfl) 𝔟 sA
  let NK := Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 sA
  let NL := Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) (𝔟.map (algebraMap A A')) (algebraMap A A' sA)
  have hK := mem_normalizedBlowupChart_iff A S s sA rfl hs0 𝔟 (fun x hx => ⟨⟨x, hS hx⟩, Ideal.subset_span hx, rfl⟩)
    (div_mem_adjoinQuotients_of_span A S s 𝔟 le_rfl)
  have hs0' : Ψ s ≠ 0 := (map_ne_zero_iff _ Ψ.toRingHom.injective).2 hs0
  have hL := mem_normalizedBlowupChart_iff A' (Ψ '' S) (Ψ s) (algebraMap A A' sA) rfl hs0' (𝔟.map (algebraMap A A'))
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨algebraMap A A' ⟨x, hS hx⟩, Ideal.mem_map_of_mem _ (Ideal.subset_span hx), rfl⟩)
    (div_mem_adjoinQuotients_of_span A' (Ψ '' S) (Ψ s) _ (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun a ha =>
      Ideal.subset_span ⟨a, ha, rfl⟩)))
  let β : Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s →+* NK := RingHom.codRestrict ((algebraMap K _).comp (algebraMap (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s) K)) NK
    (fun x => (hK x).2 x.2)
  have hβ : Function.Bijective β := by
    refine ⟨fun x y hxy => Subtype.ext (algebraMap_away_injective (K := K) s hs0 (congrArg Subtype.val hxy)), fun y => ?_⟩
    obtain ⟨x, hx⟩ := algebraMap_away_surjective (K := K) s hs0 (y : Localization.Away (algebraMap A K sA))
    have hxm : x ∈ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s := (hK x).1 (hx ▸ y.2)
    exact ⟨⟨x, hxm⟩, Subtype.ext hx⟩
  let β' : Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A' (Ψ '' S) (Ψ s) →+* NL := RingHom.codRestrict ((algebraMap L _).comp
    (algebraMap (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A' (Ψ '' S) (Ψ s)) L)) NL (fun x => (hL x).2 x.2)
  have hβ' : Function.Bijective β' := by
    refine ⟨fun x y hxy => Subtype.ext (algebraMap_away_injective (K := L) (Ψ s) hs0' (congrArg Subtype.val hxy)), fun y => ?_⟩
    obtain ⟨x, hx⟩ := algebraMap_away_surjective (K := L) (Ψ s) hs0' (y : Localization.Away (algebraMap A' L (algebraMap A A' sA)))
    have hxm : x ∈ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A' (Ψ '' S) (Ψ s) := (hL x).1 (hx ▸ y.2)
    exact ⟨⟨x, hxm⟩, Subtype.ext hx⟩
  let e' := RingEquiv.ofBijective β' hβ'
  let cm := (Algebra.TensorProduct.comm A NK A').toRingEquiv
  let f : Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s →+* Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A' (Ψ '' S) (Ψ s) :=
    (e'.symm : NL →+* _).comp ((Φ.toRingEquiv : A' ⊗[A] NK →+* NL).comp
      ((cm : NK ⊗[A] A' →+* A' ⊗[A] NK).comp ((algebraMap NK (NK ⊗[A] A')).comp β)))
  have hfs : f.Smooth := by
    refine RingHom.Smooth.comp (RingHom.Smooth.comp (RingHom.Smooth.comp (RingHom.Smooth.comp
      (RingHom.Smooth.of_bijective hβ) ?_) (RingHom.Smooth.of_bijective cm.bijective))
      (RingHom.Smooth.of_bijective Φ.toRingEquiv.bijective)) (RingHom.Smooth.of_bijective e'.symm.bijective)
    exact RingHom.smooth_algebraMap.2 inferInstance
  have hf : ∀ x, (f x : L) = Ψ x := by
    intro x
    have h0 := hΦ (β x) 1 x 0 (by rw [pow_zero, mul_one]; rfl)
    have h1 : ((Φ (1 ⊗ₜ β x) : NL) : Localization.Away (algebraMap A' L (algebraMap A A' sA))) =
        algebraMap L _ (Ψ x) := by
      rw [h0, pow_zero, mul_one, map_one, one_mul]
      rfl
    have h2 : f x = e'.symm (Φ (1 ⊗ₜ β x)) := rfl
    have h3 : β' (f x) = Φ (1 ⊗ₜ β x) := by
      rw [h2]; exact e'.apply_symm_apply _
    have h4 := congrArg Subtype.val h3
    rw [h1] at h4
    exact algebraMap_away_injective (K := L) (Ψ s) hs0' h4
  have hmem : ∀ x ∈ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s, Ψ x ∈ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A' (Ψ '' S) (Ψ s) := fun x hx => hf ⟨x, hx⟩ ▸ (f ⟨x, hx⟩).2
  refine ⟨hmem, ?_⟩
  have : restrictMap Ψ _ _ hmem = f := RingHom.ext fun x => Subtype.ext (hf x).symm
  rw [this]
  exact hfs

end

end

end Desingularization.FunctorialResolution.JetTubes.SmoothRestriction
