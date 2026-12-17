import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.HalfOpenBoxCone

open Classical

namespace Desingularization.SemistableReduction.RationalConeComplexes
namespace FiniteConeCoordinates

variable {n : ℕ} {r : Fin n → ℕ}

theorem isPointed_points {X : RationalConeComplex n r} {s : WeightedPointConfig n r} (hs : s.IsAdapted X) (i : Fin n) : IsPointed (s.A i) := by
  refine ⟨X.l i, fun a ha => ?_⟩
  rw [(hs.mem i a ha).2.2]
  have := hs.cpos
  exact_mod_cast (by omega : 0 < s.c)

theorem isCoordinates_coordsOf {k : ℕ} {B : Finset (RatVec k)} {g : RatVec k → ℚ} {p : RatVec k}
    (h : ∃ a, IsCoordinates B g p a) : IsCoordinates B g p (coordsOf B g p) := by
  unfold coordsOf; rw [dif_pos h]; exact h.choose_spec

theorem coords_nonneg (D : SubdivisionStepData n r) (i : Fin n) (p a : RatVec (r i)) : 0 ≤ D.coords i p a := by
  unfold SubdivisionStepData.coords coordsOf
  split_ifs with h
  · exact h.choose_spec.1 a
  · exact le_rfl

theorem mem_cellCone_of_mem_finiteCone_simplex {D : SubdivisionStepData n r} (hD : D.IsAdmissible) {i : Fin n} {ρ : Finset (RatVec (r i))}
    (hρ : D.s.IsSimplex i ρ) {p : RatVec (r i)} (hp : p ∈ finiteCone ρ) : p ∈ D.X.cellCone i := by
  rw [← hD.st.gen i]; exact finiteCone_mono hρ.1 hp

end FiniteConeCoordinates

theorem simplexCoordsAreCoords_of_existsUniqueCoordinates (hExistsUniqueCoordinates : ExistsUniqueCoordinates) : SimplexCoordsAreCoords := by
  intro n r D hD i p hp
  have hp' : p ∈ finiteCone (D.s.A i) := by rw [hD.st.gen i]; exact hp
  exact FiniteConeCoordinates.isCoordinates_coordsOf (hExistsUniqueCoordinates _ _ _ _ (FiniteConeCoordinates.isPointed_points hD.st i) (hD.simp i) hp').exists

namespace FiniteConeCoordinates

variable {n : ℕ} {r : Fin n → ℕ}

theorem coords_eq_of_isCoordinates (hExistsUniqueCoordinates : ExistsUniqueCoordinates) {D : SubdivisionStepData n r} (hD : D.IsAdmissible) {i : Fin n} {p : RatVec (r i)}
    {a : RatVec (r i) → ℚ} (ha : IsCoordinates (D.s.A i) (D.s.w i) p a) : D.coords i p = a := by
  have hp : p ∈ finiteCone (D.s.A i) := ⟨a, ha.1, ha.2.2.2⟩
  exact (hExistsUniqueCoordinates _ _ _ _ (isPointed_points hD.st i) (hD.simp i) hp).unique
    (isCoordinates_coordsOf ⟨a, ha⟩) ha

theorem coords_zero (hExistsUniqueCoordinates : ExistsUniqueCoordinates) {D : SubdivisionStepData n r} (hD : D.IsAdmissible) (i : Fin n) : D.coords i 0 = 0 := by
  have h0 : (0 : RatVec (r i)) ∈ D.X.cellCone i := zero_mem_finiteCone _
  obtain ⟨hn, hz, -, hs⟩ := simplexCoordsAreCoords_of_existsUniqueCoordinates hExistsUniqueCoordinates n r D hD i 0 h0
  have hl := congrArg (D.X.l i) hs
  rw [map_zero, map_sum] at hl
  have hc : (0 : ℚ) < D.s.c := by
    have := hD.st.cpos
    exact_mod_cast (by omega : 0 < D.s.c)
  have hterm : ∀ v ∈ D.s.A i, D.X.l i (D.coords i 0 v • v) = D.coords i 0 v * D.s.c := fun v hv => by
    rw [map_smul, smul_eq_mul, (hD.st.mem i v hv).2.2]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul] at hl
  have hsum : ∑ v ∈ D.s.A i, D.coords i 0 v = 0 := by
    rcases mul_eq_zero.mp hl.symm with h | h
    · exact h
    · exact absurd h hc.ne'
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hn v)).mp hsum
  funext v
  by_cases hv : v ∈ D.s.A i
  · exact hall v hv
  · exact hz v hv

theorem coords_of_mem_finiteCone_simplex (hExistsUniqueCoordinates : ExistsUniqueCoordinates) (hMemConeIffSupportSubset : MemConeIffSupportSubset) {D : SubdivisionStepData n r} (hD : D.IsAdmissible) {i : Fin n}
    {ρ : Finset (RatVec (r i))} (hρ : D.s.IsSimplex i ρ) {q : RatVec (r i)} (hq : q ∈ finiteCone ρ) :
    (∀ v, v ∉ ρ → D.coords i q v = 0) ∧ q = ∑ v ∈ ρ, D.coords i q v • v := by
  have hc := simplexCoordsAreCoords_of_existsUniqueCoordinates hExistsUniqueCoordinates n r D hD i q (mem_cellCone_of_mem_finiteCone_simplex hD hρ hq)
  have hsupp := (hMemConeIffSupportSubset _ _ _ _ _ _ (hD.simp i) hc hρ).mp hq
  have hz : ∀ v, v ∉ ρ → D.coords i q v = 0 := fun v hv =>
    le_antisymm (not_lt.mp fun h => hv (hsupp v h)) (coords_nonneg D i q v)
  refine ⟨hz, ?_⟩
  rw [Finset.sum_subset hρ.1 (fun v _ hv => by rw [hz v hv, zero_smul])]
  exact hc.2.2.2

theorem markedPoint_mem_finiteCone (D : SubdivisionStepData n r) (i : Fin n) (ρ : Finset (RatVec (r i))) : D.markedPoint i ρ ∈ finiteCone ρ := by
  unfold SubdivisionStepData.markedPoint markedPointOf
  split_ifs with h
  · exact halfOpenBox_subset_finiteCone h.some_mem.2
  · exact zero_mem_finiteCone _

end FiniteConeCoordinates

theorem markedPointOfSubset : MarkedPointOfSubset := by
  intro n r X s M hX hs hsimp hM i ω ρ hρ hωρ
  have hind : IsLinearIndep ρ := hsimp i ρ hρ
  have hsub : halfOpenBox ω ⊆ halfOpenBox ρ := FiniteConeCoordinates.halfOpenBox_mono hωρ
  have h1 := hM.one i ρ hρ
  unfold markedPointOf
  by_cases hr : (M i ∩ halfOpenBox ρ).Nonempty
  · rw [dif_pos hr]
    have hm := hr.some_mem
    constructor
    · intro hc
      have h' : (M i ∩ halfOpenBox ω).Nonempty := ⟨_, hm.1, FiniteConeCoordinates.mem_halfOpenBox_of_mem_finiteCone_of_subset hind hωρ hm.2 hc⟩
      rw [dif_pos h']
      exact h1 ⟨h'.some_mem.1, hsub h'.some_mem.2⟩ hm
    · intro hc
      rw [dif_neg]
      rintro ⟨q, hq1, hq2⟩
      have he := h1 ⟨hq1, hsub hq2⟩ hm
      have hq3 := FiniteConeCoordinates.halfOpenBox_subset_finiteCone hq2
      rw [he] at hq3
      exact hc hq3
  · rw [dif_neg hr]
    have h' : ¬ (M i ∩ halfOpenBox ω).Nonempty := fun ⟨q, hq1, hq2⟩ => hr ⟨q, hq1, hsub hq2⟩
    rw [dif_neg h']
    exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem markedPointMapFace_of_simplicesCompatibleWithFaces (hSimplicesCompatibleWithFaces : SimplicesCompatibleWithFaces) : MarkedPointMapFace := by
  intro n r X s M hX hs hsimp hM j i hji ρ hρ
  have hinj := hX.inj j i hji
  have hρ' : s.IsSimplex i (ρ.image (X.g j i)) := (hSimplicesCompatibleWithFaces n r X s hX hs j i hji).1 ρ hρ
  have hbox := FiniteConeCoordinates.halfOpenBox_image (X.g j i) hinj ρ
  unfold markedPointOf
  by_cases h : (M j ∩ halfOpenBox ρ).Nonempty
  · have hm := h.some_mem
    have hg : X.g j i h.some ∈ M i ∩ halfOpenBox (ρ.image (X.g j i)) := by
      refine ⟨?_, by rw [hbox]; exact ⟨_, hm.2, rfl⟩⟩
      have : X.g j i h.some ∈ X.g j i '' M j := ⟨_, hm.1, rfl⟩
      rw [hM.comp j i hji] at this
      exact this.1
    have h' : (M i ∩ halfOpenBox (ρ.image (X.g j i))).Nonempty := ⟨_, hg⟩
    rw [dif_pos h', dif_pos h]
    exact hM.one i _ hρ' h'.some_mem hg
  · rw [dif_neg h, map_zero, dif_neg]
    rintro ⟨q, hq1, hq2⟩
    rw [hbox] at hq2
    obtain ⟨m, hm, rfl⟩ := hq2
    have hmσ : m ∈ X.cellCone j := by
      rw [← hs.gen j]; exact FiniteConeCoordinates.finiteCone_mono hρ.1 (FiniteConeCoordinates.halfOpenBox_subset_finiteCone hm)
    have : X.g j i m ∈ M i ∩ X.faceCone j i := ⟨hq1, ⟨m, hmσ, rfl⟩⟩
    rw [← hM.comp j i hji] at this
    obtain ⟨m', hm', he⟩ := this
    rw [hinj he] at hm'
    exact h ⟨m, hm', hm⟩

end Desingularization.SemistableReduction.RationalConeComplexes
