import Desingularization.SemistableReduction.InitialFrames.SeparableGeneratorsOfRelations
import Desingularization.SemistableReduction.InitialFrames.FiniteTatePresentations
universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.SeparableRelations
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

theorem exists_finset_adjoin_eq_top_of_essFiniteType {k K : Type*} [Field k] [Field K] [Algebra k K] (h : Algebra.EssFiniteType k K) :
    ∃ s : Finset K, ∀ x : K, x ∈ IntermediateField.adjoin k (s : Set K) := by
  obtain ⟨s, hloc⟩ := h.cond
  refine ⟨s, fun x => ?_⟩
  obtain ⟨⟨a, u⟩, hx⟩ := IsLocalization.mk'_surjective
    ((IsUnit.submonoid K).comap (algebraMap (Algebra.adjoin k (s : Set K)) K)) x
  have hspec := IsLocalization.mk'_spec K a u
  have hx' : IsLocalization.mk' K a u = x := hx
  rw [hx'] at hspec
  have hu : algebraMap _ K (u : Algebra.adjoin k (s : Set K)) ≠ 0 := (u.2 : IsUnit _).ne_zero
  have hxe : x = algebraMap _ K a / algebraMap _ K (u : Algebra.adjoin k (s : Set K)) := by
    rw [← hspec]; field_simp
  rw [hxe]
  have h1 : ∀ z : Algebra.adjoin k (s : Set K),
      algebraMap _ K z ∈ IntermediateField.adjoin k (s : Set K) :=
    fun z => IntermediateField.algebra_adjoin_le_adjoin k _ z.2
  exact div_mem (h1 a) (h1 u)

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

theorem exists_algebraicIndependent_mem_sup_fieldRange (T : HullSetting p η n n' j m)
    (hadd : ∀ x y, T.restriction (x + y) = T.restriction x + T.restriction y ∧ T.restriction (x * y) = T.restriction x * T.restriction y)
    (hC : ∀ x : T.KK, x.1 ∈ T.K' → T.restriction x = MvPowerSeries.C x.1) :
    ∃ z : Fin m → P, AlgebraicIndependent T.K' z ∧ ∀ l, z l ∈ T.K' ⊔ η.fieldRange.toSubfield := by
  classical
  let R : T.KK →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P :=
    { toFun := T.restriction
      map_one' := by have := hC 1 T.K'.one_mem; simpa using this
      map_mul' := fun x y => (hadd x y).2
      map_zero' := by have := hC 0 T.K'.zero_mem; simpa using this
      map_add' := fun x y => (hadd x y).1 }
  have hR : ∀ x, R x = T.restriction x := fun x => rfl
  obtain ⟨ys, hys, hgauss⟩ := T.indep
  choose cf hcf using fun l => (Finsupp.mem_span_range_iff_exists_finsupp).1 (hys l).1
  let z : Fin m → P := fun l => (cf l).sum fun i a => (a : P) * η (i : K)
  have zKK : ∀ l, z l ∈ T.KK := fun l =>
    Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ (T.le₂ (cf l i).2) (T.L_le i)
  have zsup : ∀ l, z l ∈ T.K' ⊔ η.fieldRange.toSubfield := fun l =>
    Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ (le_sup_left (a := T.K') (cf l i).2)
      (le_sup_right (b := η.fieldRange.toSubfield) ⟨i, rfl⟩)
  have hRz : ∀ l, R ⟨z l, zKK l⟩ = ys l := by
    intro l
    have hsum : (⟨z l, zKK l⟩ : T.KK) = (cf l).sum fun i a =>
        (⟨a, T.le₂ a.2⟩ : T.KK) * ⟨η (i : K), T.L_le i⟩ := by
      apply Subtype.ext
      simp only [z, Finsupp.sum]
      push_cast
      rfl
    rw [hsum, map_finsuppSum, ← hcf l]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [map_mul, hR, hC _ (cf l i).2, hR]
    have hL := T.lift_L (i : K)
    simp only [HullSetting.restriction] at hL ⊢
    rw [hL]
    show _ = ((cf l i : P)) • T.H.ex i
    rw [MvPowerSeries.smul_eq_C_mul]
  refine ⟨z, ?_, zsup⟩
  rw [algebraicIndependent_iff]
  intro G hG
  let ι : T.K' →+* T.KK := Subfield.inclusion T.le₂
  let z' : Fin m → T.KK := fun l => ⟨z l, zKK l⟩
  have h1 : MvPolynomial.eval₂ ι z' G = 0 := by
    apply Subtype.ext
    have : (T.KK.subtype (MvPolynomial.eval₂ ι z' G)) = MvPolynomial.aeval z G := by
      rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
      rfl
    simpa using this.trans hG
  have h2 : MvPolynomial.aeval ys (G.map T.K'.subtype) = 0 := by
    have := congrArg R h1
    rw [map_zero, MvPolynomial.hom_eval₂] at this
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    convert this using 2
    · ext c
      · simp only [RingHom.coe_comp, Function.comp_apply]
        rw [hR, hC _ c.2]
        rfl
    · funext l; exact (hRz l).symm
  have h3 : G.map T.K'.subtype = 0 := by
    ext I
    have := hgauss (G.map T.K'.subtype) I
    rw [h2] at this
    have h0 : Desingularization.NonarchimedeanAnalysis.supNorm (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) = 0 := by simp [Desingularization.NonarchimedeanAnalysis.supNorm]
    rw [h0] at this
    simpa using norm_le_zero_iff.1 this
  exact MvPolynomial.map_injective _ T.K'.subtype_injective (by rw [h3, map_zero])

end
end Desingularization.SemistableReduction.AffinoidFrames.SeparableRelations
