import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ResidueIndependenceExtension
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ValuationResidueField

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def valuesMulIndependentCards (F : IntermediateField k Ω) : Set ℕ := {m | ∃ x : Fin m → Ω, (∀ i, x i ∈ F) ∧ ValuesMulIndependent k w x}

def residuesAlgebraicIndependentCards (F : IntermediateField k Ω) : Set ℕ :=
  {m | ∃ W : Fin m → Ω, (∀ i, W i ∈ F) ∧ ResiduesAlgebraicIndependent k w W}

variable {w}

theorem restrictValuation_apply (F : IntermediateField k Ω) (x : F) : restrictValuation w F x = w (x : Ω) := rfl

theorem valuesMulIndependent_restrictValuation_iff (F : IntermediateField k Ω) {m : ℕ} (x : Fin m → F) :
    ValuesMulIndependent k (restrictValuation w F) x ↔ ValuesMulIndependent k w (fun i => (x i : Ω)) := by
  unfold ValuesMulIndependent
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i h => h1 i (Subtype.ext h), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i h => h1 i (by simp only []; rw [h]; rfl), h2⟩

theorem residuesAlgebraicIndependent_restrictValuation_iff (F : IntermediateField k Ω) {m : ℕ} (W : Fin m → F) :
    ResiduesAlgebraicIndependent k (restrictValuation w F) W ↔ ResiduesAlgebraicIndependent k w (fun i => (W i : Ω)) := by
  have h : ∀ P : MvPolynomial (Fin m) k, ((MvPolynomial.aeval W P : F) : Ω) =
      MvPolynomial.aeval (fun i => (W i : Ω)) P :=
    fun P => DFunLike.congr_fun (MvPolynomial.comp_aeval W F.val) P
  unfold ResiduesAlgebraicIndependent
  constructor
  · intro hW P hP
    rw [← h]
    exact hW P hP
  · intro hW P hP
    rw [restrictValuation_apply, h]
    exact hW P hP

theorem setOf_valuesMulIndependent_eq (F : IntermediateField k Ω) :
    {m | ∃ x : Fin m → F, ValuesMulIndependent k (restrictValuation w F) x} = valuesMulIndependentCards w F := by
  ext m
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun i => x i, fun i => (x i).2, (valuesMulIndependent_restrictValuation_iff F x).mp hx⟩
  · rintro ⟨x, hxF, hx⟩
    exact ⟨fun i => ⟨x i, hxF i⟩, (valuesMulIndependent_restrictValuation_iff F _).mpr hx⟩

theorem setOf_residuesAlgebraicIndependent_eq (F : IntermediateField k Ω) :
    {m | ∃ W : Fin m → F, ResiduesAlgebraicIndependent k (restrictValuation w F) W} = residuesAlgebraicIndependentCards w F := by
  ext m
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun i => x i, fun i => (x i).2, (residuesAlgebraicIndependent_restrictValuation_iff F x).mp hx⟩
  · rintro ⟨x, hxF, hx⟩
    exact ⟨fun i => ⟨x i, hxF i⟩, (residuesAlgebraicIndependent_restrictValuation_iff F _).mpr hx⟩

theorem rationalRank_restrictValuation (F : IntermediateField k Ω) : rationalRank k (restrictValuation w F) = sSup (valuesMulIndependentCards w F) := by
  unfold rationalRank
  rw [setOf_valuesMulIndependent_eq]

theorem residueTrdeg_restrictValuation (F : IntermediateField k Ω) : residueTrdeg k (restrictValuation w F) = sSup (residuesAlgebraicIndependentCards w F) := by
  unfold residueTrdeg
  rw [setOf_residuesAlgebraicIndependent_eq]

theorem valuesMulIndependentCards_mono {l K : IntermediateField k Ω} (hle : l ≤ K) : valuesMulIndependentCards w l ⊆ valuesMulIndependentCards w K :=
  fun _ ⟨x, hx, h⟩ => ⟨x, fun i => hle (hx i), h⟩

theorem residuesAlgebraicIndependentCards_mono {l K : IntermediateField k Ω} (hle : l ≤ K) : residuesAlgebraicIndependentCards w l ⊆ residuesAlgebraicIndependentCards w K :=
  fun _ ⟨x, hx, h⟩ => ⟨x, fun i => hle (hx i), h⟩

theorem zero_mem_valuesMulIndependentCards (F : IntermediateField k Ω) : 0 ∈ valuesMulIndependentCards w F :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun _ _ _ _ => Subsingleton.elim _ _⟩

theorem zero_mem_residuesAlgebraicIndependentCards (hw : IsAdmissibleBase k Ω w) (F : IntermediateField k Ω) : 0 ∈ residuesAlgebraicIndependentCards w F := by
  refine ⟨fun i => ((fun i : Fin 0 => (i.elim0 : valuationSubalgebra hw)) i : Ω), fun i => i.elim0, ?_⟩
  rw [residuesAlgebraicIndependent_iff]
  exact algebraicIndependent_empty_type_iff.mpr (algebraMap (groundResidueField hw) (ResidueField hw)).injective

theorem sSup_le_sSup_of_subset {S T : Set ℕ} (hST : S ⊆ T) (hT : BddAbove T) : sSup S ≤ sSup T := by
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, csSup_empty]
    exact bot_le
  · exact csSup_le_csSup hT h hST

theorem isIntegral_mono {l K : IntermediateField k Ω} (hle : l ≤ K) {c : Ω} (hc : IsIntegral l c) :
    IsIntegral K c := by
  obtain ⟨p, hp, hev⟩ := hc
  refine ⟨p.map (IntermediateField.inclusion hle).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hev

theorem isIntegral_of_mem (K : IntermediateField k Ω) {x : Ω} (hx : x ∈ K) : IsIntegral K x :=
  isIntegral_algebraMap (R := K) (x := (⟨x, hx⟩ : K))

theorem exists_isIntegral_sub_lt_self (K : IntermediateField k Ω) {z : Ω} (hz : IsIntegral K z) (hz0 : z ≠ 0) :
    ∃ c, IsIntegral K c ∧ w (z - c) < w z :=
  ⟨z, hz, by
    rw [sub_self, map_zero]
    exact pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr hz0)⟩

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ValuationResidueField
