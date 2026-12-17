import Desingularization.SemistableReduction.ChartsOfValuations.SmallValueIdeal
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.StandardCoordinates
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {r c s : ℕ} {x : Fin r → Ω} {y : Fin c → Ω} {W : Fin s → Ω}

theorem residueSeparableOver_of_eval_derivative_eq_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {θ : Ω}
    {G : (MvPolynomial (Fin r ⊕ Fin c ⊕ Fin s) k)[X]}
    (hxlt : ∀ i, w (x i) < 1) (hylt : ∀ j, w (y j) < 1) (hW : Desingularization.AlgebraicIndependentResidues k w W) (hθ1 : w θ ≤ 1)
    (hG0 : (G.map (MvPolynomial.aeval (Sum.elim x (Sum.elim y W))).toRingHom).eval θ = 0)
    (hG1 : w ((derivative (G.map (MvPolynomial.aeval (Sum.elim x (Sum.elim y W))).toRingHom)).eval θ) = 1) :
    ResidueSeparableOver w (localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range (Sum.elim x (Sum.elim y W)))))) W := by
  set T := Sum.elim x (Sum.elim y W) with hTdef
  set B := Algebra.adjoin k (insert θ (Set.range T))
  have hT1 : ∀ i, w (T i) ≤ 1 := by
    rintro (i | i | i)
    · exact (hxlt i).le
    · exact (hylt i).le
    · exact (ResidueIndependence.valuation_eq_one hW i).le
  have hB1 : ∀ g ∈ B, w g ≤ 1 :=
    IntegerSubalgebra.valuation_le_one_of_mem_adjoin hw (by rintro z (rfl | ⟨i, rfl⟩); exacts [hθ1, hT1 i])
  have hR : localizationAtCenterSubalgebra w B ≤ valuationSubalgebra hw := fun f hf => (mem_valuationSubalgebra hw).mpr (valuation_le_one_of_mem_localizationAtCenterSubalgebra hB1 f hf)
  obtain ⟨κ, _, _, ρ, -, hρ⟩ := exists_surjective_residue_algHom hw
  let Wv : Fin s → valuationSubalgebra hw := fun l => ⟨W l, (ResidueIndependence.valuation_eq_one hW l).le⟩
  let Tv : (Fin r ⊕ Fin c ⊕ Fin s) → valuationSubalgebra hw := fun i => ⟨T i, hT1 i⟩
  let θv : valuationSubalgebra hw := ⟨θ, hθ1⟩
  set E := IntermediateField.adjoin k (Set.range fun l => ρ (Wv l))
  let Wb : Fin s → E := fun l => ⟨ρ (Wv l), IntermediateField.subset_adjoin k _ ⟨l, rfl⟩⟩
  let ψb : MvPolynomial (Fin r ⊕ Fin c ⊕ Fin s) k →+* E :=
    (MvPolynomial.aeval (Sum.elim 0 (Sum.elim 0 Wb))).toRingHom
  have hcompT : (valuationSubalgebra hw).val.toRingHom.comp (MvPolynomial.aeval (R := k) Tv).toRingHom =
      (MvPolynomial.aeval T).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; simp [Tv]
  have hcompE : (algebraMap E κ).comp ψb = ρ.toRingHom.comp (MvPolynomial.aeval (R := k) Tv).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [ψb]
    · rintro (i | i | i)
      · simp only [ψb, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X, Sum.elim_inl, Pi.zero_apply, map_zero]
        exact ((hρ _).mpr (hxlt i)).symm
      · simp only [ψb, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, map_zero]
        exact ((hρ _).mpr (hylt i)).symm
      · simp [ψb, Tv, Wb, Wv]; rfl
  have hcoe : ∀ P : (MvPolynomial (Fin r ⊕ Fin c ⊕ Fin s) k)[X],
      (((P.map (MvPolynomial.aeval (R := k) Tv).toRingHom).eval θv : valuationSubalgebra hw) : Ω) =
        (P.map (MvPolynomial.aeval T).toRingHom).eval θ := fun P => by
    have := ResidueAndValueIndependence.map_eval_map P (MvPolynomial.aeval (R := k) Tv).toRingHom (valuationSubalgebra hw).val.toRingHom θv
    rw [hcompT] at this; exact this
  have hres : ∀ P : (MvPolynomial (Fin r ⊕ Fin c ⊕ Fin s) k)[X],
      aeval (ρ θv) (P.map ψb) = ρ ((P.map (MvPolynomial.aeval (R := k) Tv).toRingHom).eval θv) := fun P => by
    have := ResidueAndValueIndependence.map_eval_map P (MvPolynomial.aeval (R := k) Tv).toRingHom ρ.toRingHom θv
    rw [← hcompE] at this
    rw [aeval_def, eval₂_map, ← eval_map]; exact this.symm
  have hsep : IsSeparable E (ρ θv) := by
    refine ResidueAndValueIndependence.isSeparable_of_aeval_derivative_ne_zero (G.map ψb) (ρ θv) ?_ ?_
    · rw [hres]
      have : (G.map (MvPolynomial.aeval (R := k) Tv).toRingHom).eval θv = 0 :=
        Subtype.ext (by rw [hcoe]; exact hG0)
      rw [this, map_zero]
    · rw [derivative_map, hres]
      intro h0
      have := (hρ _).mp h0
      rw [hcoe, ← derivative_map, hG1] at this
      exact lt_irrefl _ this
  set L := IntermediateField.adjoin E {ρ θv}
  have hgen : ∀ g ∈ B, ∃ hg : w g ≤ 1, ρ ⟨g, hg⟩ ∈ L := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with rfl | ⟨i, rfl⟩
      · exact ⟨hθ1, IntermediateField.mem_adjoin_simple_self E _⟩
      · refine ⟨hT1 i, ?_⟩
        rcases i with i | i | i
        · rw [(hρ _).mpr (hxlt i)]; exact zero_mem _
        · rw [(hρ _).mpr (hylt i)]; exact zero_mem _
        · exact L.algebraMap_mem (Wb i)
    | algebraMap a =>
      refine ⟨(valuationSubalgebra hw).algebraMap_mem a, ?_⟩
      have : ρ ⟨algebraMap k Ω a, (valuationSubalgebra hw).algebraMap_mem a⟩ = algebraMap k κ a := ρ.commutes a
      rw [this, IsScalarTower.algebraMap_apply k E κ]
      exact L.algebraMap_mem _
    | add a b _ _ ha hb =>
      obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
      refine ⟨(valuationSubalgebra hw).add_mem ha1 hb1, ?_⟩
      have := add_mem ha2 hb2; rwa [← map_add] at this
    | mul a b _ _ ha hb =>
      obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
      refine ⟨(valuationSubalgebra hw).mul_mem ha1 hb1, ?_⟩
      have := mul_mem ha2 hb2; rwa [← map_mul] at this
  refine (residueSeparableOver_iff hw ρ hρ hR Wv).mpr fun f hf => ?_
  have hmem : ρ ⟨f, hR hf⟩ ∈ L := by
    have hf' := hf
    obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf'
    obtain ⟨hg1, hgL⟩ := hgen g hg
    obtain ⟨hh1', hhL⟩ := hgen h hh
    have hh0 : ρ ⟨h, hh1'⟩ ≠ 0 := fun h0 => by
      have := (hρ _).mp h0; simp only [hh1] at this; exact lt_irrefl _ this
    have hne : h ≠ 0 := fun h0 => by rw [h0, map_zero] at hh1; exact zero_ne_one hh1
    have e : (⟨g / h, hR hf⟩ : valuationSubalgebra hw) * ⟨h, hh1'⟩ = ⟨g, hg1⟩ :=
      Subtype.ext (by show g / h * h = g; field_simp)
    have e2 : ρ ⟨g / h, hR hf⟩ = ρ ⟨g, hg1⟩ / ρ ⟨h, hh1'⟩ := by
      rw [eq_div_iff hh0, ← map_mul, e]
    rw [e2]; exact div_mem hgL hhL
  have := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable E κ).mpr hsep
  have h1 : IsSeparable E (⟨_, hmem⟩ : L) := Algebra.IsSeparable.isSeparable E _
  unfold IsSeparable at h1 ⊢
  rwa [← minpoly.algHom_eq L.val Subtype.val_injective] at h1

end Desingularization.SemistableReduction.Charts.StandardCoordinates
