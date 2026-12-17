import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.ResidueTranscendenceDegree
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

universe u

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} (L : IntermediateField κ Ω)

def unitBallSubring : Subring Ω where
  carrier := {x | x ∈ L ∧ w x ≤ 1}
  mul_mem' := fun ha hb => ⟨L.mul_mem ha.1 hb.1, by rw [map_mul]; exact mul_le_one' ha.2 hb.2⟩
  one_mem' := ⟨L.one_mem, by simp⟩
  add_mem' := fun ha hb => ⟨L.add_mem ha.1 hb.1, le_trans (w.map_add _ _) (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨L.zero_mem, by simp⟩
  neg_mem' := fun ha => ⟨L.neg_mem ha.1, by rw [Valuation.map_neg]; exact ha.2⟩

def unitBallToValuationSubring : unitBallSubring w L →+* (Desingularization.restrict w L).valuationSubring where
  toFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def unitBallResidue : unitBallSubring w L →+* ResidueField (Desingularization.restrict w L).valuationSubring :=
  (residue _).comp (unitBallToValuationSubring w L)

theorem unitBallResidue_eq_zero_iff (x : unitBallSubring w L) : unitBallResidue w L x = 0 ↔ w (x : Ω) < 1 := by
  show residue _ (unitBallToValuationSubring w L x) = 0 ↔ _
  rw [residue_eq_zero_iff]
  rfl

theorem mem_unitBallSubring_of_mem_centerLocalization (D : Subalgebra κ Ω) (hD : ∀ x ∈ D, x ∈ L ∧ w x ≤ 1) :
    ∀ x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w D, x ∈ unitBallSubring w L := by
  rintro _ ⟨g, hg, h, hh, hw, rfl⟩
  refine ⟨L.div_mem (hD g hg).1 (hD h hh).1, ?_⟩
  rw [map_div₀, hw, div_one]
  exact (hD g hg).2

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω}

def centerLocalizationSubring (D : Subalgebra κ Ω) : Subring Ω where
  carrier := Desingularization.LogResolution.LocalMonomialization.centerLocalization w D
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, hw, rfl⟩ ⟨g', hg', h', hh', hw', rfl⟩
    exact ⟨g * g', D.mul_mem hg hg', h * h', D.mul_mem hh hh', by rw [map_mul, hw, hw', one_mul],
      by rw [div_mul_div_comm]⟩
  one_mem' := ⟨1, D.one_mem, 1, D.one_mem, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, hw, rfl⟩ ⟨g', hg', h', hh', hw', rfl⟩
    have h0 : h ≠ 0 := fun h0 => by simp [h0] at hw
    have h0' : h' ≠ 0 := fun h0 => by simp [h0] at hw'
    exact ⟨g * h' + h * g', D.add_mem (D.mul_mem hg hh') (D.mul_mem hh hg'), h * h', D.mul_mem hh hh',
      by rw [map_mul, hw, hw', one_mul], by rw [div_add_div _ _ h0 h0']⟩
  zero_mem' := ⟨0, D.zero_mem, 1, D.one_mem, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨g, hg, h, hh, hw, rfl⟩
    exact ⟨-g, D.neg_mem hg, h, hh, hw, by rw [neg_div]⟩

theorem mem_centerSubring_of_mem (D : Subalgebra κ Ω) {x : Ω} (hx : x ∈ D) : x ∈ centerLocalizationSubring w D :=
  ⟨x, hx, 1, D.one_mem, by simp, by simp⟩

variable (L : IntermediateField κ Ω) (D : Subalgebra κ Ω) (hD : ∀ x ∈ D, x ∈ L ∧ w x ≤ 1)

def centerLocalizationToUnitBall : centerLocalizationSubring w D →+* unitBallSubring w L where
  toFun x := ⟨x.1, mem_unitBallSubring_of_mem_centerLocalization w L D hD x.1 x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def centerLocalizationToResidueField : centerLocalizationSubring w D →+* ResidueField (Desingularization.restrict w L).valuationSubring :=
  (unitBallResidue w L).comp (centerLocalizationToUnitBall w L D hD)

theorem centerResidueMap_eq_zero_iff (x : centerLocalizationSubring w D) : centerLocalizationToResidueField w L D hD x = 0 ↔ w (x : Ω) < 1 :=
  unitBallResidue_eq_zero_iff w L _

include hD in
theorem valuation_le_one_of_mem_centerSubring (x : centerLocalizationSubring w D) : w (x : Ω) ≤ 1 := (mem_unitBallSubring_of_mem_centerLocalization w L D hD x.1 x.2).2

theorem centerResidueMap_ne_zero_iff (x : centerLocalizationSubring w D) : centerLocalizationToResidueField w L D hD x ≠ 0 ↔ w (x : Ω) = 1 := by
  rw [ne_eq, centerResidueMap_eq_zero_iff]
  constructor
  · intro h
    exact le_antisymm (valuation_le_one_of_mem_centerSubring w L D hD x) (not_lt.1 h)
  · intro h
    rw [h]
    exact lt_irrefl _

theorem coe_sum_pMonomial_mul_pow_centerSubring {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) (U : ι → centerLocalizationSubring w D)
    (A : (ι → Fin p) → centerLocalizationSubring w D) :
    ((∑ I, pMonomial p U I * A I ^ p : centerLocalizationSubring w D) : Ω) = ∑ I, pMonomial p (fun i => (U i : Ω)) I * (A I : Ω) ^ p := by
  have := map_sum (centerLocalizationSubring w D).subtype (fun I => pMonomial p U I * A I ^ p) Finset.univ
  simp only [map_mul, map_pow, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.map_pMonomial] at this
  exact this

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} (L : IntermediateField κ Ω)
  [Algebra κ (Desingularization.restrict w L).valuationSubring] [IsScalarTower κ (Desingularization.restrict w L).valuationSubring L]
  (D : Subalgebra κ Ω) (hD : ∀ x ∈ D, x ∈ L ∧ w x ≤ 1)

theorem centerResidueMap_algebraMap (c : κ) :
    centerLocalizationToResidueField w L D hD ⟨algebraMap κ Ω c, mem_centerSubring_of_mem w D (D.algebraMap_mem c)⟩ =
      algebraMap κ (ResidueField (Desingularization.restrict w L).valuationSubring) c := by
  rw [IsScalarTower.algebraMap_apply κ (Desingularization.restrict w L).valuationSubring
    (ResidueField (Desingularization.restrict w L).valuationSubring) c, ResidueField.algebraMap_eq]
  show residue _ (unitBallToValuationSubring w L _) = _
  congr 1
  apply Subtype.ext
  rw [show ((algebraMap κ (Desingularization.restrict w L).valuationSubring c : (Desingularization.restrict w L).valuationSubring) : L) =
    algebraMap κ L c by rw [IsScalarTower.algebraMap_apply κ (Desingularization.restrict w L).valuationSubring L c]; rfl]
  rfl

noncomputable def centerLocalizationResidueSubfield : IntermediateField κ (ResidueField (Desingularization.restrict w L).valuationSubring) :=
  { (centerLocalizationToResidueField w L D hD).range with
    algebraMap_mem' := fun c => ⟨_, centerResidueMap_algebraMap w L D hD c⟩
    inv_mem' := by
      rintro _ ⟨x, rfl⟩
      by_cases h0 : centerLocalizationToResidueField w L D hD x = 0
      · rw [h0, inv_zero]; exact ⟨0, map_zero _⟩
      · have hx1 : w (x : Ω) = 1 := (centerResidueMap_ne_zero_iff w L D hD x).1 h0
        obtain ⟨g, hg, h, hh, hw, hxe⟩ := x.2
        have hg1 : w g = 1 := by
          have := hx1; rw [hxe, map_div₀, hw, div_one] at this; exact this
        have hmem : (x : Ω)⁻¹ ∈ centerLocalizationSubring w D := ⟨h, hh, g, hg, hg1, by rw [hxe, inv_div]⟩
        refine ⟨⟨_, hmem⟩, ?_⟩
        have hx0 : (x : Ω) ≠ 0 := by intro h0'; rw [h0', map_zero] at hx1; exact zero_ne_one hx1
        have hmul : (⟨_, hmem⟩ : centerLocalizationSubring w D) * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
        have := congrArg (centerLocalizationToResidueField w L D hD) hmul
        rw [map_mul, map_one] at this
        exact eq_inv_of_mul_eq_one_left this }

theorem adjoin_le_centerResidueField (S : Set (ResidueField (Desingularization.restrict w L).valuationSubring))
    (hS : S ⊆ Set.range (centerLocalizationToResidueField w L D hD)) : IntermediateField.adjoin κ S ≤ centerLocalizationResidueSubfield w L D hD :=
  IntermediateField.adjoin_le_iff.2 hS

theorem centerResidueMap_mem_of_generators (k1 : IntermediateField κ (ResidueField (Desingularization.restrict w L).valuationSubring)) (G : Set Ω)
    (hDG : D = Algebra.adjoin κ G)
    (hG : ∀ g (hg : g ∈ G), centerLocalizationToResidueField w L D hD ⟨g, mem_centerSubring_of_mem w D (hDG ▸ Algebra.subset_adjoin hg)⟩ ∈ k1) :
    ∀ x : centerLocalizationSubring w D, centerLocalizationToResidueField w L D hD x ∈ k1 := by
  have hDk : ∀ d (hd : d ∈ Algebra.adjoin κ G), centerLocalizationToResidueField w L D hD ⟨d, mem_centerSubring_of_mem w D (hDG ▸ hd)⟩ ∈ k1 := by
    intro d hd
    induction hd using Algebra.adjoin_induction with
    | mem g hg => exact hG g hg
    | algebraMap c =>
      have := centerResidueMap_algebraMap w L D hD c
      rw [this]
      exact k1.algebraMap_mem c
    | add a b ha hb iha ihb =>
      have e : (⟨a + b, mem_centerSubring_of_mem w D (hDG ▸ Subalgebra.add_mem _ ha hb)⟩ : centerLocalizationSubring w D) =
        ⟨a, mem_centerSubring_of_mem w D (hDG ▸ ha)⟩ + ⟨b, mem_centerSubring_of_mem w D (hDG ▸ hb)⟩ := rfl
      rw [e, map_add]
      exact add_mem iha ihb
    | mul a b ha hb iha ihb =>
      have e : (⟨a * b, mem_centerSubring_of_mem w D (hDG ▸ Subalgebra.mul_mem _ ha hb)⟩ : centerLocalizationSubring w D) =
        ⟨a, mem_centerSubring_of_mem w D (hDG ▸ ha)⟩ * ⟨b, mem_centerSubring_of_mem w D (hDG ▸ hb)⟩ := rfl
      rw [e, map_mul]
      exact mul_mem iha ihb
  intro x
  obtain ⟨g, hg, h, hh, hw, hxe⟩ := x.2
  have hh0 : h ≠ 0 := fun h0 => by rw [h0, map_zero] at hw; exact zero_ne_one hw
  have hg' := hDk g (hDG ▸ hg)
  have hh' := hDk h (hDG ▸ hh)
  have hpsih : centerLocalizationToResidueField w L D hD ⟨h, mem_centerSubring_of_mem w D hh⟩ ≠ 0 := (centerResidueMap_ne_zero_iff w L D hD _).2 hw
  have hmul : x * ⟨h, mem_centerSubring_of_mem w D hh⟩ = ⟨g, mem_centerSubring_of_mem w D hg⟩ :=
    Subtype.ext (by show (x : Ω) * h = g; rw [hxe, div_mul_cancel₀ _ hh0])
  have := congrArg (centerLocalizationToResidueField w L D hD) hmul
  rw [map_mul] at this
  rw [← eq_div_iff hpsih] at this
  rw [this]
  exact div_mem hg' hh'

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis
