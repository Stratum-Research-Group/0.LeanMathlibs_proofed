import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.FarPolynomialValuation
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.RankResidueTranscendence

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def valueSpace (F : IntermediateField k Ω) : Set ℕ := {m | ∃ x : Fin m → Ω, (∀ i, x i ∈ F) ∧ IsValueIndependent k w x}

def rationalRankAddResidueTranscendenceDegree (F : IntermediateField k Ω) : Set ℕ :=
  {m | ∃ W : Fin m → Ω, (∀ i, W i ∈ F) ∧ IsResidueAlgIndependent k w W}

variable {w}

theorem restrict_apply (F : IntermediateField k Ω) (x : F) : restrict w F x = w (x : Ω) := rfl

theorem valueIndependent_restrict (F : IntermediateField k Ω) {m : ℕ} (x : Fin m → F) :
    IsValueIndependent k (restrict w F) x ↔ IsValueIndependent k w (fun i => (x i : Ω)) := by
  unfold IsValueIndependent
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i h => h1 i (Subtype.ext h), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i h => h1 i (by simp only []; rw [h]; rfl), h2⟩

theorem residueIndependent_restrict (F : IntermediateField k Ω) {m : ℕ} (W : Fin m → F) :
    IsResidueAlgIndependent k (restrict w F) W ↔ IsResidueAlgIndependent k w (fun i => (W i : Ω)) := by
  have h : ∀ P : MvPolynomial (Fin m) k, ((MvPolynomial.aeval W P : F) : Ω) =
      MvPolynomial.aeval (fun i => (W i : Ω)) P :=
    fun P => DFunLike.congr_fun (MvPolynomial.comp_aeval W F.val) P
  unfold IsResidueAlgIndependent
  constructor
  · intro hW P hP
    rw [← h]
    exact hW P hP
  · intro hW P hP
    rw [restrict_apply, h]
    exact hW P hP

theorem valueIndepCards_eq (F : IntermediateField k Ω) :
    {m | ∃ x : Fin m → F, IsValueIndependent k (restrict w F) x} = valueSpace w F := by
  ext m
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun i => x i, fun i => (x i).2, (valueIndependent_restrict F x).mp hx⟩
  · rintro ⟨x, hxF, hx⟩
    exact ⟨fun i => ⟨x i, hxF i⟩, (valueIndependent_restrict F _).mpr hx⟩

theorem residueIndepCards_eq (F : IntermediateField k Ω) :
    {m | ∃ W : Fin m → F, IsResidueAlgIndependent k (restrict w F) W} = rationalRankAddResidueTranscendenceDegree w F := by
  ext m
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun i => x i, fun i => (x i).2, (residueIndependent_restrict F x).mp hx⟩
  · rintro ⟨x, hxF, hx⟩
    exact ⟨fun i => ⟨x i, hxF i⟩, (residueIndependent_restrict F _).mpr hx⟩

theorem ratRank_eq (F : IntermediateField k Ω) : rationalRank k (restrict w F) = sSup (valueSpace w F) := by
  unfold rationalRank
  rw [valueIndepCards_eq]

theorem resTrdeg_eq (F : IntermediateField k Ω) : residueTranscendenceDegree k (restrict w F) = sSup (rationalRankAddResidueTranscendenceDegree w F) := by
  unfold residueTranscendenceDegree
  rw [residueIndepCards_eq]

theorem valueIndepCards_mono {l K : IntermediateField k Ω} (hle : l ≤ K) : valueSpace w l ⊆ valueSpace w K :=
  fun _ ⟨x, hx, h⟩ => ⟨x, fun i => hle (hx i), h⟩

theorem residueIndepCards_mono {l K : IntermediateField k Ω} (hle : l ≤ K) : rationalRankAddResidueTranscendenceDegree w l ⊆ rationalRankAddResidueTranscendenceDegree w K :=
  fun _ ⟨x, hx, h⟩ => ⟨x, fun i => hle (hx i), h⟩

theorem zero_mem_valueIndepCards (F : IntermediateField k Ω) : 0 ∈ valueSpace w F :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun _ _ _ _ => Subsingleton.elim _ _⟩

theorem zero_mem_residueIndepCards (hw : trivialValuation k Ω w) (F : IntermediateField k Ω) : 0 ∈ rationalRankAddResidueTranscendenceDegree w F := by
  refine ⟨fun i => ((fun i : Fin 0 => (i.elim0 : valuationRing hw)) i : Ω), fun i => i.elim0, ?_⟩
  rw [residueIndependent_iff]
  exact algebraicIndependent_empty_type_iff.mpr (algebraMap (baseResidueField hw) (ResidueField hw)).injective

theorem sSup_le_of_subset {S T : Set ℕ} (hST : S ⊆ T) (hT : BddAbove T) : sSup S ≤ sSup T := by
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, csSup_empty]
    exact bot_le
  · exact csSup_le_csSup hT h hST

theorem integers_mono {l K : IntermediateField k Ω} (hle : l ≤ K) {c : Ω} (hc : IsIntegral l c) :
    IsIntegral K c := by
  obtain ⟨p, hp, hev⟩ := hc
  refine ⟨p.map (IntermediateField.inclusion hle).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hev

theorem mem_integers_of_mem (K : IntermediateField k Ω) {x : Ω} (hx : x ∈ K) : IsIntegral K x :=
  isIntegral_algebraMap (R := K) (x := (⟨x, hx⟩ : K))

theorem approx_self (K : IntermediateField k Ω) {z : Ω} (hz : IsIntegral K z) (hz0 : z ≠ 0) :
    ∃ c, IsIntegral K c ∧ w (z - c) < w z :=
  ⟨z, hz, by
    rw [sub_self, map_zero]
    exact pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr hz0)⟩

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.RankResidueTranscendence
