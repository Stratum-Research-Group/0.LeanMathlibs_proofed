import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.SlicePatching
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
open Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies (VariableIndex)
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogNorm
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

section
variable {A : LocalizedFrame vk}
theorem mem_interior_of_hasNormalizedTubeNeighborhood (P : A.Point → Prop) (S : Set (NormalizedTubeSpace A)) (hPS : ∀ u : NormalizedTubeSpace A, P u.1 → u ∈ S) (u : NormalizedTubeSpace A)
    (h : HasNormalizedTubeNeighborhood A.F P u.1) : u ∈ interior S :=
  interior_mono (fun z hz => hPS z hz) ((hasNormalizedTubeNeighborhood_iff_mem_interior P u).1 h)

theorem hasNormalizedTubeNeighborhood_of_mem_interior (P : A.Point → Prop) (S : Set (NormalizedTubeSpace A)) (hSatisfiesP : ∀ u ∈ S, P u.1) (u : NormalizedTubeSpace A)
    (h : u ∈ interior S) : HasNormalizedTubeNeighborhood A.F P u.1 :=
  (hasNormalizedTubeNeighborhood_iff_mem_interior P u).2 (interior_mono (by intro u hu; exact hSatisfiesP u hu) h)

theorem logNorm_idealPow_sub_le_mul_iff (L : AlgebraicLemmas vk) (a b : StableRationalIdeal A) (w : NormalizedTubeSpace A) (y : ℝ) :
    A.logNorm (idealPow a.1.1 b.1.2) w.1 - A.logNorm (idealPow b.1.1 a.1.2) w.1 ≤ y * ((a.1.2 * b.1.2 : ℕ) : ℝ) ↔
      logNorm a w - logNorm b w ≤ y := by
  rw [logNorm_sub_le_iff L]
  exact log_sub_log_le_iff (idealNorm_idealPow_pos L a _ w) (idealNorm_idealPow_pos L b _ w)

theorem linearIndependent_logNorm_coe_of_linearIndependent {r : ℕ} (a : Fin r → StableRationalIdeal A) (w : NormalizedTubeSpace A) (h : LinearIndependent ℚ fun l => logNorm (a l) w) :
    LinearIndependent ℚ fun l => A.logNorm (a l).1.1 w.1 := by
  have := linearIndependent_natCast_mul (fun l => (a l).1.2) (fun l => (a l).2.2) h
  convert this using 1
  funext l
  have := stableRationalIdeal_exponent_pos (a l)
  unfold logNorm
  field_simp
end

variable (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (Y : CubeSystem vk)
include L Fm C

theorem toPointwiseModelSystem_refinesOnHighRankLocus (h5 : ExistsNearbyBoundingIdealOfRankOfCodim vk) (m : ℕ) (hc : (Y.A ∅).CodimLE m) (hs : ∀ S, (Y.A S).ExtendsEquivalenceOnSmallerFrames m S.card) :
    (toPointwiseModelSystem L Fm C Y).RefinesOnHighRankLocus := by
  intro S Z Ψ Cs hC hind
  obtain ⟨Z', hZ', hnear, heq⟩ := h5 (Y.A S) m S.card (frame_codim_of_codim_empty Fm Y S hc) (hs S) Z.1 Ψ.1.1
    ((fun u : NormalizedTubeSpace (Y.A S) => u.1) '' Cs) Z.2 Ψ.2.1 (by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (by rintro _ ⟨u, hu, rfl⟩; exact hC hu)
    (by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨a, ha, hli⟩ := hind u hu
      exact ⟨fun l => (a l).1.1, fun l => ⟨(a l).2.1, ha l⟩, linearIndependent_logNorm_coe_of_linearIndependent a u hli⟩)
  exact ⟨⟨Z', hZ'⟩, fun u hu => mem_interior_of_hasNormalizedTubeNeighborhood _ _ (fun z hz => hz) u (hnear u.1 ⟨u, hu, rfl⟩),
    fun w hw => heq w.1 w.2 hw⟩

theorem toPointwiseModelSystem_hasLocalCharts (n : ℕ) (h6 : ExistsBoundingIdealNearClassOfDimLe vk n) (hn : (Y.A ∅).degreeZeroTrdeg ≤ n) (m : ℕ) (hc : (Y.A ∅).CodimLE m)
    (hs : (Y.A (ValuationSpaceFamilies.cubeVariables 0)).ExtendsEquivalenceOnSmallerFrames m 0) : (toPointwiseModelSystem L Fm C Y).toGerm.HasLocalCharts := by
  intro w J
  obtain ⟨I, hI, hcl⟩ := h6 (Y.A (ValuationSpaceFamilies.cubeVariables 0)) m (by rw [frame_dim_eq Fm]; exact hn) (frame_codim_of_codim_empty Fm Y _ hc) hs
    w.1 w.2 J.1.1 J.2.1
  refine ⟨⟨I, hI⟩, fun w' hw' => mem_interior_of_hasNormalizedTubeNeighborhood _ _ (fun z hz => hz) w' (hcl w'.1 ⟨w'.2, fun J' hJ' => ?_⟩)⟩
  have e : logNorm (⟨(J', 1), hJ', one_pos⟩ : StableRationalIdeal (Y.A (ValuationSpaceFamilies.cubeVariables 0))) w' =
      logNorm (⟨(J', 1), hJ', one_pos⟩ : StableRationalIdeal (Y.A (ValuationSpaceFamilies.cubeVariables 0))) w := hw' ⟨(J', 1), hJ', one_pos⟩
  unfold logNorm at e
  simp only [Nat.cast_one, div_one] at e
  exact idealNorm_eq_of_log_eq L hJ'.1 hJ'.1 w'.2.1 w.2.1 e

theorem toPointwiseModelSystem_hasCompatibleDominations (h3 : PatchingForFamiliesOfCodim vk) (m : ℕ) (hc : (Y.A ∅).CodimLE m) (hl : ∀ S, (Y.A S).ExtendsEquivalenceBelowCodim m) (i : ℕ) :
    (toPointwiseModelSystem L Fm C Y).toGerm.HasCompatibleDominations i := by
  intro nn K₀ K ψ a' a I s₀ s _ _ ha hK₀ hK hle
  have hM : (0 : ℝ) < ((ψ.num.1.2 * ψ.den.1.2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos ψ.num.2.2 ψ.den.2.2)
  have see2 : ∀ (t : StableModel (Y.A (ValuationSpaceFamilies.cubeVariables i))) (u : NormalizedTubeSpace (Y.A (ValuationSpaceFamilies.cubeVariables i))),
      u ∈ interior (dominanceLocus t ψ.num) ∩ interior (dominanceLocus t ψ.den) →
      HasNormalizedTubeNeighborhood (Y.A (ValuationSpaceFamilies.cubeVariables i)).F (fun z => (Y.A (ValuationSpaceFamilies.cubeVariables i)).BoundsIdealAt t.1 (idealPow ψ.num.1.1 ψ.den.1.2) z ∧
        (Y.A (ValuationSpaceFamilies.cubeVariables i)).BoundsIdealAt t.1 (idealPow ψ.den.1.1 ψ.num.1.2) z) u.1 := fun t u hu => by
    rw [← interior_inter] at hu
    exact hasNormalizedTubeNeighborhood_of_mem_interior _ _ (fun z hz => ⟨(boundsIdealAt_idealPow_iff L C ψ.num.2.1 ψ.den.2.2).2 hz.1,
      (boundsIdealAt_idealPow_iff L C ψ.den.2.1 ψ.num.2.2).2 hz.2⟩) u hu
  obtain ⟨t₀, t, ht₀, ht⟩ := h3 (Y.A (ValuationSpaceFamilies.cubeVariables i)) m (frame_codim_of_codim_empty Fm Y _ hc) (hl _) nn
    ((fun u : NormalizedTubeSpace (Y.A (ValuationSpaceFamilies.cubeVariables i)) => u.1) '' K₀) (fun l => (fun u : NormalizedTubeSpace (Y.A (ValuationSpaceFamilies.cubeVariables i)) => u.1) '' K l)
    (idealPow ψ.num.1.1 ψ.den.1.2) (idealPow ψ.den.1.1 ψ.num.1.2) I.1.1 s₀.1 (fun l => (s l).1)
    (a' * _) (a * _) (isStableIdeal_idealPow C ψ.num.2.1 _) (isStableIdeal_idealPow C ψ.den.2.1 _) I.2.1 s₀.2 (fun l => (s l).2)
    (mul_lt_mul_of_pos_right ha hM) (by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (fun l => by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (by rintro _ ⟨u, hu, rfl⟩; exact see2 s₀ u (hK₀ hu))
    (fun l => by rintro _ ⟨u, hu, rfl⟩; exact see2 (s l) u (hK l hu))
    (fun l => by
      rintro _ ⟨u, hu, rfl⟩ hx
      obtain ⟨h1, h2⟩ := hle l ⟨hu, (logNorm_idealPow_sub_le_mul_iff L ψ.num ψ.den u a).1 hx⟩
      refine ⟨⟨u, h1, rfl⟩, ?_⟩
      have h2' : u ∈ interior (dominanceLocus (s l) (toRationalIdeal s₀) ∩ dominanceLocus s₀ (toRationalIdeal (s l))) := by
        rw [interior_inter]; exact h2
      exact hasNormalizedTubeNeighborhood_of_mem_interior _ _ (fun z hz => hz) u h2')
  have pout : ∀ (s' t' : StableModel (Y.A (ValuationSpaceFamilies.cubeVariables i))) (K' : Set (NormalizedTubeSpace (Y.A (ValuationSpaceFamilies.cubeVariables i)))),
      (∀ w ∈ (fun u : NormalizedTubeSpace (Y.A (ValuationSpaceFamilies.cubeVariables i)) => u.1) '' K',
        HasNormalizedTubeNeighborhood (Y.A (ValuationSpaceFamilies.cubeVariables i)).F ((Y.A (ValuationSpaceFamilies.cubeVariables i)).BoundsIdealAt t'.1 I.1.1) w ∧
        HasNormalizedTubeNeighborhood (Y.A (ValuationSpaceFamilies.cubeVariables i)).F ((Y.A (ValuationSpaceFamilies.cubeVariables i)).BoundsIdealAt t'.1 s'.1) w ∧
        (HasNormalizedTubeNeighborhood (Y.A (ValuationSpaceFamilies.cubeVariables i)).F ((Y.A (ValuationSpaceFamilies.cubeVariables i)).BoundsIdealAt s'.1 I.1.1) w →
          HasNormalizedTubeNeighborhood (Y.A (ValuationSpaceFamilies.cubeVariables i)).F ((Y.A (ValuationSpaceFamilies.cubeVariables i)).BoundsIdealAt s'.1 t'.1) w)) →
      K' ⊆ interior (dominanceLocus t' I) ∧ K' ⊆ interior (dominanceLocus t' (toRationalIdeal s')) ∧
        K' ∩ interior (dominanceLocus s' I) ⊆ interior (dominanceLocus s' (toRationalIdeal t')) := fun s' t' K' h =>
    ⟨fun u hu => mem_interior_of_hasNormalizedTubeNeighborhood _ _ (fun z hz => hz) u (h u.1 ⟨u, hu, rfl⟩).1,
     fun u hu => mem_interior_of_hasNormalizedTubeNeighborhood _ _ (fun z hz => hz) u (h u.1 ⟨u, hu, rfl⟩).2.1,
     fun u hu => mem_interior_of_hasNormalizedTubeNeighborhood _ _ (fun z hz => hz) u ((h u.1 ⟨u, hu.1, rfl⟩).2.2
       (hasNormalizedTubeNeighborhood_of_mem_interior _ _ (fun z hz => hz) u hu.2))⟩
  refine ⟨⟨t₀, ht₀.1⟩, fun l => ⟨t l, (ht l).1.1⟩, pout s₀ ⟨t₀, ht₀.1⟩ K₀ ht₀.2, fun l =>
    ⟨pout (s l) ⟨t l, (ht l).1.1⟩ (K l) (ht l).1.2, fun u hu => ?_⟩⟩
  have := (ht l).2 u.1 ⟨u, hu.1, rfl⟩ ((logNorm_idealPow_sub_le_mul_iff L ψ.num ψ.den u a').2 hu.2)
  show u ∈ interior (dominanceLocus (⟨t l, (ht l).1.1⟩ : StableModel _) (toRationalIdeal ⟨t₀, ht₀.1⟩)) ∩
    interior (dominanceLocus (⟨t₀, ht₀.1⟩ : StableModel _) (toRationalIdeal ⟨t l, (ht l).1.1⟩))
  rw [← interior_inter]
  exact mem_interior_of_hasNormalizedTubeNeighborhood _ _ (fun z hz => hz) u this

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogNorm
