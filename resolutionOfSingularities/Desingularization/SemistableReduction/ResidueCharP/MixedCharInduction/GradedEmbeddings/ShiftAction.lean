import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
noncomputable section

open Set
open MvPolynomial
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding IsGoodShiftRadius IsCoordShift
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction hiding IsStartingAction mem_ring_of_eq_localizationAtCenter StandingHypotheses ring_subset norm_le_one_of_mem_ring startingAction isStartingAction_startingAction eq_startingAction_of_isStartingAction exists_isStartingAction_hasSameLeadingTerms algHom_ext_of_eq_on_ring le_sup_adjoin_simple sup_adjoin_simple_le_sup_adjoin_range isIsometricPoint_iff mem_sup_adjoin_simple mem_sup_adjoin_simple_of_fin_one preservesValuation_iff isCoordShift_unique coord_mem_ring
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k κ : Type u} [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)]

theorem isIsometricPoint_restrictValuation_iff {M : IntermediateField k (OfResidueField κ)} {P : M →ₐ[k] OfResidueField κ} :
    IsIsometricPoint (restrictValuation (normValuation (OfResidueField κ)) M) P ↔ ∀ f, ‖P f‖ = ‖(f : OfResidueField κ)‖ := by
  constructor
  · intro h f
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (h f)
    simpa [restrictValuation, normValuation_apply] using this
  · intro h f
    ext
    simpa [restrictValuation, normValuation_apply] using h f

theorem over_normValuation_iff {M : IntermediateField k (OfResidueField κ)} {P : M →ₐ[k] OfResidueField κ} :
    PreservesValuation (normValuation (OfResidueField κ)) P ↔ ∀ f, ‖P f‖ = ‖(f : OfResidueField κ)‖ := by
  constructor
  · intro h f
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (h f)
    simpa [normValuation_apply] using this
  · intro h f
    ext
    simpa [normValuation_apply] using h f

section
variable {K : IntermediateField k (OfResidueField κ)} (C : ValuationChart (normValuation (OfResidueField κ)) K)

theorem norm_le_one_of_mem_ring {f : OfResidueField κ} (hf : f ∈ C.R) : ‖f‖ ≤ 1 := by
  obtain ⟨B, hB, hR⟩ := C.aff
  have hf' : f ∈ localizationAtCenter (normValuation (OfResidueField κ)) B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf'
  have hg1 := hB.2.1 g hg
  rw [normValuation_apply] at h1 hg1
  have h1' : ‖h‖ = 1 := by simpa using congrArg (fun x : ℝ≥0 => (x : ℝ)) h1
  rw [norm_div, h1', div_one]
  exact_mod_cast hg1

theorem mem_ring_of_mem_subalgebra {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation (OfResidueField κ))) (OfResidueField κ)} (hR : (C.R : Set (OfResidueField κ)) = localizationAtCenter (normValuation (OfResidueField κ)) B)
    {g : OfResidueField κ} (hg : g ∈ B) : g ∈ C.R := by
  have : g ∈ localizationAtCenter (normValuation (OfResidueField κ)) B := ⟨g, hg, 1, one_mem _, by simp, by simp⟩
  rw [← hR] at this
  exact this

theorem ring_subset : (C.R : Set (OfResidueField κ)) ⊆ K := by
  intro f hf
  obtain ⟨B, hB, hR⟩ := C.aff
  have hf' : f ∈ localizationAtCenter (normValuation (OfResidueField κ)) B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf'
  have hgK : g ∈ K := (hB.2.2 g).2 ⟨g, hg, 1, one_mem _, by simp⟩
  have hhK : h ∈ K := (hB.2.2 h).2 ⟨h, hh, 1, one_mem _, by simp⟩
  show g / h ∈ K
  exact div_mem hgK hhK

theorem t_mem_ring (i : C.CoordinateIndex) : C.coord i ∈ C.R := by
  rcases i with i | i | i
  · exact (C.x_mem i).1
  · exact (C.y_mem i).1
  · exact C.W_mem i

theorem algHom_ext_of_eq_on_ring {F : Type u} [Field F] [Algebra k F] {Q₁ Q₂ : K →ₐ[k] F}
    (h : ∀ f : K, (f : OfResidueField κ) ∈ C.R → Q₁ f = Q₂ f) : Q₁ = Q₂ := by
  obtain ⟨B, hB, hR⟩ := C.aff
  ext f
  obtain ⟨g, hg, h', hh, hf⟩ := (hB.2.2 f).1 f.2
  have hgK : g ∈ K := (hB.2.2 g).2 ⟨g, hg, 1, one_mem _, by simp⟩
  have hhK : h' ∈ K := (hB.2.2 h').2 ⟨h', hh, 1, one_mem _, by simp⟩
  have e : f = (⟨g, hgK⟩ : K) / ⟨h', hhK⟩ := Subtype.ext (by rw [IntermediateField.coe_div]; exact hf)
  rw [e, map_div₀, map_div₀, h _ (mem_ring_of_mem_subalgebra C hR hg), h _ (mem_ring_of_mem_subalgebra C hR hh)]

variable [IsAlgClosed (OfResidueField κ)]

theorem shift_unique (hPS : ValuationCharts.ExistsUniquePointWithCoordinates k (OfResidueField κ) (normValuation (OfResidueField κ))) (j : Fin C.c)
    {P Q₁ Q₂ : K →ₐ[k] OfResidueField κ} {b : OfResidueField κ} (hP : PreservesValuation (normValuation (OfResidueField κ)) P) (hb : ‖b‖ < 1)
    (h1 : IsChartTranslate C j P b Q₁) (h2 : IsChartTranslate C j P b Q₂) : Q₁ = Q₂ := by
  have hRK := ring_subset C
  let ι : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation (OfResidueField κ))] K :=
    { toFun := (fun f => ⟨f, hRK f.2⟩), map_one' := rfl, map_mul' := (fun _ _ => rfl),
      map_zero' := rfl, map_add' := (fun _ _ => rfl), commutes' := (fun _ => rfl) }
  have hP' := over_normValuation_iff.1 hP
  let rs : (K →ₐ[k] OfResidueField κ) → (K →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation (OfResidueField κ))] OfResidueField κ) :=
    fun P => P.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation (OfResidueField κ)))
  have hcen : ValuationCharts.IsCentred (normValuation (OfResidueField κ)) C ((rs P).comp ι) := fun f => by
    refine ⟨?_, fun hf => ?_⟩
    · rw [normValuation_apply, ← NNReal.coe_le_coe]
      exact (hP' (ι f)).trans_le (norm_le_one_of_mem_ring C f.2)
    · rw [normValuation_apply, ← NNReal.coe_lt_coe]
      rw [normValuation_apply, ← NNReal.coe_lt_coe] at hf
      exact (hP' (ι f)).trans_lt hf
  let T : C.CoordinateIndex → OfResidueField κ := fun i =>
    P ⟨C.coord i, hRK (t_mem_ring C i)⟩ + if i = Sum.inr (Sum.inl j) then b else 0
  have hT : ∀ i (f n : C.R), (f : OfResidueField κ) = C.coord i → (n : OfResidueField κ) = C.logScale i →
      normValuation (OfResidueField κ) (T i - (rs P).comp ι f) < normValuation (OfResidueField κ) ((rs P).comp ι n) := by
    intro i f n hf hn
    have : (⟨C.coord i, hRK (t_mem_ring C i)⟩ : K) = ι f := Subtype.ext hf.symm
    have hn' : ‖(rs P).comp ι n‖ = ‖C.logScale i‖ := (hP' (ι n)).trans (congrArg _ hn)
    rw [normValuation_apply, normValuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm, coe_nnnorm, hn']
    have e : T i - (rs P).comp ι f = if i = Sum.inr (Sum.inl j) then b else 0 := by
      change P _ + _ - P (ι f) = _
      rw [this, add_sub_cancel_left]
    rw [e]
    rcases i with i | i
    · simpa [ValuationChart.logScale] using C.valIndep.1 i
    · split_ifs
      · simpa [ValuationChart.logScale] using hb
      · simp [ValuationChart.logScale]
  obtain ⟨Q, -, hQ⟩ := hPS K C (OfResidueField κ) (normValuation (OfResidueField κ)) ((rs P).comp ι) hcen T hT
  have key : ∀ Q' : K →ₐ[k] OfResidueField κ, IsChartTranslate C j P b Q' → (rs Q').comp ι = Q := fun Q' hQ' => by
    refine hQ _ ⟨fun i f hf => ?_, fun f => ?_⟩
    · have : ι f = (⟨C.coord i, hRK (t_mem_ring C i)⟩ : K) := Subtype.ext hf
      simp only [AlgHom.comp_apply, this, T]
      exact hQ'.2 i _ rfl
    · rw [normValuation_apply, ← NNReal.coe_lt_coe]
      exact hQ'.1 (ι f) f.2
  refine algHom_ext_of_eq_on_ring C fun f hf => ?_
  have e1 := congrArg (fun φ : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation (OfResidueField κ))] OfResidueField κ => φ ⟨f, hf⟩) ((key Q₁ h1).trans (key Q₂ h2).symm)
  exact e1

end

section
variable {K : IntermediateField k (OfResidueField κ)} (C : ValuationChart (normValuation (OfResidueField κ)) K) (j : Fin C.c)
  (r : ℝ≥0) (u : OfResidueField κ)

theorem le_sup_adjoin_simple : K ≤ K ⊔ k⟮u⟯ := le_sup_left

theorem mem_sup_adjoin_simple : u ∈ K ⊔ k⟮u⟯ :=
  (le_sup_right : k⟮u⟯ ≤ K ⊔ k⟮u⟯) (mem_adjoin_simple_self k u)

theorem vecCons_apply_mem_sup_adjoin_simple (i : Fin 1) : (![u] : Fin 1 → OfResidueField κ) i ∈ K ⊔ k⟮u⟯ := by
  rw [Subsingleton.elim i 0]; exact mem_sup_adjoin_simple u

theorem sup_adjoin_simple_le_sup_adjoin_range : K ⊔ k⟮u⟯ ≤ K ⊔ adjoin k (range (![u] : Fin 1 → OfResidueField κ)) :=
  sup_le le_sup_left (le_sup_right.trans' (adjoin_le_iff.2 fun x hx => by
    rw [mem_singleton_iff.1 hx]; exact subset_adjoin k _ ⟨0, rfl⟩))

structure StandingHypotheses : Prop where
  good : ShiftDiscInSameGradedClass C j r
  gauss : IsGaussTuple (normValuation (OfResidueField κ)) K.val ![u] (fun _ => r)
  r0 : 0 < r
  r1 : r < 1
  pt : ValuationCharts.ExistsUniquePointWithCoordinates k (OfResidueField κ) (normValuation (OfResidueField κ))

variable {u} in
def IsShiftFixingAdjoined (P ψ : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ) (s : OfResidueField κ) :
    Prop :=
  IsChartTranslate C j (P.comp (IntermediateField.inclusion (le_sup_adjoin_simple u))) (P ⟨u, mem_sup_adjoin_simple u⟩ * s)
    (ψ.comp (IntermediateField.inclusion (le_sup_adjoin_simple u))) ∧ ψ ⟨u, mem_sup_adjoin_simple u⟩ = P ⟨u, mem_sup_adjoin_simple u⟩

theorem exists_isShiftFixingAdjoined_and_hasSameLeadingTerms {P : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ} {s : OfResidueField κ}
    (h : StandingHypotheses C j r u ∧ IsIsometricPoint (restrictValuation (normValuation (OfResidueField κ)) (K ⊔ k⟮u⟯)) P ∧ ‖s‖ ≤ 1) :
    ∃ ψ, IsShiftFixingAdjoined C j P ψ s ∧ HasSameLeadingTerms P ψ := by
  obtain ⟨H, hP, hs⟩ := h
  have hPi := isIsometricPoint_restrictValuation_iff.1 hP
  have hOv : PreservesValuation (normValuation (OfResidueField κ)) (P.comp (IntermediateField.inclusion (le_sup_adjoin_simple u))) :=
    over_normValuation_iff.2 fun f => hPi _
  have hu : ‖u‖ = r := (norm_le_norm_eval₂_of_isGaussTuple H.gauss).1 0
  have hb : ‖P ⟨u, mem_sup_adjoin_simple u⟩ * s‖₊ ≤ r := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, norm_mul, hPi]
    change ‖u‖ * ‖s‖ ≤ r
    rw [hu]
    exact mul_le_of_le_one_right r.2 hs
  obtain ⟨Q, hsh, hsg⟩ := H.good _ _ hOv hb
  have hG1 := isGaussTuple_comp_of_isometry (le_sup_adjoin_simple u) (vecCons_apply_mem_sup_adjoin_simple u) H.gauss P hPi
  have hG2 := isGaussTuple_of_hasSameLeadingTerms hsg hG1
  have hQ : ∀ x, ‖Q x‖ = ‖(x : OfResidueField κ)‖ := fun x => by
    rw [hsg.norm_eq, AlgHom.comp_apply, hPi]; rfl
  obtain ⟨ψ, hψ1, hψ2, hψ3⟩ :=
    exists_isometric_extension_of_isGaussTuple (le_sup_adjoin_simple u) (vecCons_apply_mem_sup_adjoin_simple u) (sup_adjoin_simple_le_sup_adjoin_range u) (fun _ => H.r0) H.gauss hQ hG2
  have hc : ψ.comp (IntermediateField.inclusion (le_sup_adjoin_simple u)) = Q := AlgHom.ext hψ1
  refine ⟨ψ, ⟨?_, hψ2 0⟩, ?_⟩
  · rw [hc]; exact hsh
  · refine hasSameLeadingTerms_of_isGaussTuple_of_eq_on_tuple (le_sup_adjoin_simple u) (vecCons_apply_mem_sup_adjoin_simple u) (sup_adjoin_simple_le_sup_adjoin_range u) H.gauss hPi ?_ fun i => (hψ2 i).symm
    rw [hc]; exact hsg

variable {C j r u}

open Classical in
noncomputable def shiftAction (P : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ)
    (s : OfResidueField κ) : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ :=
  if h : StandingHypotheses C j r u ∧ IsIsometricPoint (restrictValuation (normValuation (OfResidueField κ)) (K ⊔ k⟮u⟯)) P ∧ ‖s‖ ≤ 1 then
    Classical.choose (exists_isShiftFixingAdjoined_and_hasSameLeadingTerms C j r u h) else P

section
variable {P : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ} {s : OfResidueField κ}

theorem shiftAction_isShiftFixingAdjoined_and_hasSameLeadingTerms (H : StandingHypotheses C j r u) (hP : IsIsometricPoint (restrictValuation (normValuation (OfResidueField κ)) (K ⊔ k⟮u⟯)) P)
    (hs : ‖s‖ ≤ 1) : IsShiftFixingAdjoined C j P (shiftAction (C := C) (j := j) (r := r) P s) s ∧
      HasSameLeadingTerms P (shiftAction (C := C) (j := j) (r := r) P s) := by
  have h : StandingHypotheses C j r u ∧ IsIsometricPoint (restrictValuation (normValuation (OfResidueField κ)) (K ⊔ k⟮u⟯)) P ∧ ‖s‖ ≤ 1 := ⟨H, hP, hs⟩
  unfold shiftAction
  rw [dif_pos h]
  exact Classical.choose_spec (exists_isShiftFixingAdjoined_and_hasSameLeadingTerms C j r u h)

variable [IsAlgClosed (OfResidueField κ)]

theorem eq_shiftAction_of_isShiftFixingAdjoined (H : StandingHypotheses C j r u) (hP : IsIsometricPoint (restrictValuation (normValuation (OfResidueField κ)) (K ⊔ k⟮u⟯)) P)
    (hs : ‖s‖ ≤ 1) {ψ : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ}
    (hψ : IsShiftFixingAdjoined C j P ψ s) : ψ = shiftAction (C := C) (j := j) (r := r) P s := by
  have hPi := isIsometricPoint_restrictValuation_iff.1 hP
  have h2 := (shiftAction_isShiftFixingAdjoined_and_hasSameLeadingTerms H hP hs).1
  have hu : ‖u‖ = r := (norm_le_norm_eval₂_of_isGaussTuple H.gauss).1 0
  have hb : ‖P ⟨u, mem_sup_adjoin_simple u⟩ * s‖ < 1 := by
    rw [norm_mul, hPi]
    change ‖u‖ * ‖s‖ < 1
    rw [hu]
    exact (mul_le_of_le_one_right r.2 hs).trans_lt (by exact_mod_cast H.r1)
  have hQ := shift_unique C H.pt j (over_normValuation_iff.2 fun f => hPi _) hb hψ.1 h2.1
  refine ext_of_eq_on_tuple (le_sup_adjoin_simple u) (vecCons_apply_mem_sup_adjoin_simple u) (sup_adjoin_simple_le_sup_adjoin_range u) (fun x => ?_) (fun i => ?_)
  · exact congrArg (fun φ : K →ₐ[k] OfResidueField κ => φ x) hQ
  · rw [Subsingleton.elim i 0]
    exact hψ.2.trans h2.2.symm

end
end
end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
