import Desingularization.LogResolution.AbhyankarInequality.IndependentValuesApproximation
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.ResidueTrdegRationalRank

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def valueIndepCardSet (F : IntermediateField k Ω) : Set ℕ := {m | ∃ x : Fin m → Ω, (∀ i, x i ∈ F) ∧ Desingularization.MultiplicativelyIndependentValues w x}

def residueIndepCardSet (F : IntermediateField k Ω) : Set ℕ :=
  {m | ∃ W : Fin m → Ω, (∀ i, W i ∈ F) ∧ Desingularization.AlgebraicIndependentResidues k w W}

variable {w}

theorem restrict_apply (F : IntermediateField k Ω) (x : F) : Desingularization.restrict w F x = w (x : Ω) := rfl

theorem multiplicativelyIndependentValues_restrict_iff (F : IntermediateField k Ω) {m : ℕ} (x : Fin m → F) :
    Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w F) x ↔ Desingularization.MultiplicativelyIndependentValues w (fun i => (x i : Ω)) := by
  unfold Desingularization.MultiplicativelyIndependentValues
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i h => h1 i (Subtype.ext h), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i h => h1 i (by simp only []; rw [h]; rfl), h2⟩

theorem algebraicIndependentResidues_restrict_iff (F : IntermediateField k Ω) {m : ℕ} (W : Fin m → F) :
    Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict w F) W ↔ Desingularization.AlgebraicIndependentResidues k w (fun i => (W i : Ω)) := by
  have h : ∀ P : MvPolynomial (Fin m) k, ((MvPolynomial.aeval W P : F) : Ω) =
      MvPolynomial.aeval (fun i => (W i : Ω)) P :=
    fun P => DFunLike.congr_fun (MvPolynomial.comp_aeval W F.val) P
  unfold Desingularization.AlgebraicIndependentResidues
  constructor
  · intro hW P hP
    rw [← h]
    exact hW P hP
  · intro hW P hP
    rw [restrict_apply, h]
    exact hW P hP

theorem setOf_multiplicativelyIndependentValues_restrict_eq (F : IntermediateField k Ω) :
    {m | ∃ x : Fin m → F, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w F) x} = valueIndepCardSet w F := by
  ext m
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun i => x i, fun i => (x i).2, (multiplicativelyIndependentValues_restrict_iff F x).mp hx⟩
  · rintro ⟨x, hxF, hx⟩
    exact ⟨fun i => ⟨x i, hxF i⟩, (multiplicativelyIndependentValues_restrict_iff F _).mpr hx⟩

theorem setOf_algebraicIndependentResidues_restrict_eq (F : IntermediateField k Ω) :
    {m | ∃ W : Fin m → F, Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict w F) W} = residueIndepCardSet w F := by
  ext m
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun i => x i, fun i => (x i).2, (algebraicIndependentResidues_restrict_iff F x).mp hx⟩
  · rintro ⟨x, hxF, hx⟩
    exact ⟨fun i => ⟨x i, hxF i⟩, (algebraicIndependentResidues_restrict_iff F _).mpr hx⟩

theorem rationalRank_restrict_eq_sSup (F : IntermediateField k Ω) : Desingularization.rationalRank (Desingularization.restrict w F) = sSup (valueIndepCardSet w F) := by
  unfold Desingularization.rationalRank
  rw [setOf_multiplicativelyIndependentValues_restrict_eq]

theorem residueTrdeg_restrict_eq_sSup (F : IntermediateField k Ω) : Desingularization.residueTrdeg k (Desingularization.restrict w F) = sSup (residueIndepCardSet w F) := by
  unfold Desingularization.residueTrdeg
  rw [setOf_algebraicIndependentResidues_restrict_eq]

theorem valueIndepCardSet_mono {l K : IntermediateField k Ω} (hle : l ≤ K) : valueIndepCardSet w l ⊆ valueIndepCardSet w K :=
  fun _ ⟨x, hx, h⟩ => ⟨x, fun i => hle (hx i), h⟩

theorem residueIndepCardSet_mono {l K : IntermediateField k Ω} (hle : l ≤ K) : residueIndepCardSet w l ⊆ residueIndepCardSet w K :=
  fun _ ⟨x, hx, h⟩ => ⟨x, fun i => hle (hx i), h⟩

theorem zero_mem_valueIndepCardSet (F : IntermediateField k Ω) : 0 ∈ valueIndepCardSet w F :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun _ _ => Subsingleton.elim _ _⟩

theorem zero_mem_residueIndepCardSet (hw : IsTrivialOn k Ω w) (F : IntermediateField k Ω) : 0 ∈ residueIndepCardSet w F := by
  refine ⟨fun i => ((fun i : Fin 0 => (i.elim0 : valuationSubalgebra hw)) i : Ω), fun i => i.elim0, ?_⟩
  rw [algebraicIndependentResidues_iff]
  exact algebraicIndependent_empty_type_iff.mpr (algebraMap k (ResidueField hw)).injective

theorem sSup_le_sSup_of_subset_of_bddAbove {S T : Set ℕ} (hST : S ⊆ T) (hT : BddAbove T) : sSup S ≤ sSup T := by
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, csSup_empty]
    exact bot_le
  · exact csSup_le_csSup hT h hST

theorem isIntegral_of_le {l K : IntermediateField k Ω} (hle : l ≤ K) {c : Ω} (hc : IsIntegral l c) :
    IsIntegral K c := by
  obtain ⟨p, hp, hev⟩ := hc
  refine ⟨p.map (IntermediateField.inclusion hle).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hev

theorem isIntegral_of_mem (K : IntermediateField k Ω) {x : Ω} (hx : x ∈ K) : IsIntegral K x :=
  isIntegral_algebraMap (R := K) (x := (⟨x, hx⟩ : K))

theorem exists_isIntegral_valuation_sub_lt (K : IntermediateField k Ω) {z : Ω} (hz : IsIntegral K z) (hz0 : z ≠ 0) :
    ∃ c, IsIntegral K c ∧ w (z - c) < w z :=
  ⟨z, hz, by
    rw [sub_self, map_zero]
    exact pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr hz0)⟩

end Desingularization.LogResolution.Henselization.ResidueTrdegRationalRank
