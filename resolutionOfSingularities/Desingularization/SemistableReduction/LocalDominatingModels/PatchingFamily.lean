import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.PatchGluing
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
open Desingularization.Patching (Variable)
namespace Desingularization.SemistableReduction.Cubes.LogNorm
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {A : LocalizedFrame k}
theorem mem_interior_of_hasNeighborhoodOnLink (P : A.Point → Prop) (S : Set (LocusPoint A)) (hPS : ∀ u : LocusPoint A, P u.1 → u ∈ S) (u : LocusPoint A)
    (h : HasNeighborhoodOnLink A.F P u.1) : u ∈ interior S :=
  interior_mono (fun z hz => hPS z hz) ((hasNeighborhoodOnLink_iff_mem_interior P u).1 h)

theorem hasNeighborhoodOnLink_of_mem_interior (P : A.Point → Prop) (S : Set (LocusPoint A)) (hSP : ∀ u ∈ S, P u.1) (u : LocusPoint A)
    (h : u ∈ interior S) : HasNeighborhoodOnLink A.F P u.1 :=
  (hasNeighborhoodOnLink_iff_mem_interior P u).2 (interior_mono (by intro u hu; exact hSP u hu) h)

theorem logNorm_powIdeal_sub_le_iff (L : LocalAlgebraInputs k) (a b : StableQIdeal A) (w : LocusPoint A) (y : ℝ) :
    A.logNorm (powIdeal a.1.1 b.1.2) w.1 - A.logNorm (powIdeal b.1.1 a.1.2) w.1 ≤ y * ((a.1.2 * b.1.2 : ℕ) : ℝ) ↔
      logNorm a w - logNorm b w ≤ y := by
  rw [logNorm_sub_le_iff L]
  exact log_sub_log_le_iff (idealNorm_powIdeal_pos L a _ w) (idealNorm_powIdeal_pos L b _ w)

theorem linearIndependent_log_of_logNorm {r : ℕ} (a : Fin r → StableQIdeal A) (w : LocusPoint A) (h : LinearIndependent ℚ fun l => logNorm (a l) w) :
    LinearIndependent ℚ fun l => A.logNorm (a l).1.1 w.1 := by
  have := linearIndependent_natCast_mul (fun l => (a l).1.2) (fun l => (a l).2.2) h
  convert this using 1
  funext l
  have := stableQIdeal_denom_pos (a l)
  unfold logNorm
  field_simp
end

variable (L : LocalAlgebraInputs k) (Fm : CubeTorusBallProperties k) (C : NormCalculus k) (Y : CubeSystem k)
include L Fm C

theorem pointwiseCalculus_independentValuesInterior (h5 : ExistsRefinementOfSmallerCodim k) (m : ℕ) (hc : (Y.A ∅).CodimLE m) (hs : ∀ S, (Y.A S).ExistsIdealSeeingOfSmaller m S.card) :
    (pointwiseCalculus L Fm C Y).IndependentValuesInterior := by
  intro S Z Ψ Cs hC hind
  obtain ⟨Z', hZ', hnear, heq⟩ := h5 (Y.A S) m S.card (codim_frame_of_codim_frame_empty Fm Y S hc) (hs S) Z.1 Ψ.1.1
    ((fun u : LocusPoint (Y.A S) => u.1) '' Cs) Z.2 Ψ.2.1 (by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (by rintro _ ⟨u, hu, rfl⟩; exact hC hu)
    (by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨a, ha, hli⟩ := hind u hu
      exact ⟨fun l => (a l).1.1, fun l => ⟨(a l).2.1, ha l⟩, linearIndependent_log_of_logNorm a u hli⟩)
  exact ⟨⟨Z', hZ'⟩, fun u hu => mem_interior_of_hasNeighborhoodOnLink _ _ (fun z hz => hz) u (hnear u.1 ⟨u, hu, rfl⟩),
    fun w hw => heq w.1 w.2 hw⟩

theorem hasLocalDominatingModels (n : ℕ) (h6 : HasLocalDominatingModelsUpToDim k n) (hn : (Y.A ∅).effectiveDim ≤ n) (m : ℕ) (hc : (Y.A ∅).CodimLE m)
    (hs : (Y.A (Desingularization.Patching.cubeVariables 0)).ExistsIdealSeeingOfSmaller m 0) : (pointwiseCalculus L Fm C Y).toGerm.HasLocalCharts := by
  intro w J
  obtain ⟨I, hI, hcl⟩ := h6 (Y.A (Desingularization.Patching.cubeVariables 0)) m (by rw [dim_frame_eq_dim_frame_empty Fm]; exact hn) (codim_frame_of_codim_frame_empty Fm Y _ hc) hs
    w.1 w.2 J.1.1 J.2.1
  refine ⟨⟨I, hI⟩, fun w' hw' => mem_interior_of_hasNeighborhoodOnLink _ _ (fun z hz => hz) w' (hcl w'.1 ⟨w'.2, fun J' hJ' => ?_⟩)⟩
  have e : logNorm (⟨(J', 1), hJ', one_pos⟩ : StableQIdeal (Y.A (Desingularization.Patching.cubeVariables 0))) w' =
      logNorm (⟨(J', 1), hJ', one_pos⟩ : StableQIdeal (Y.A (Desingularization.Patching.cubeVariables 0))) w := hw' ⟨(J', 1), hJ', one_pos⟩
  unfold logNorm at e
  simp only [Nat.cast_one, div_one] at e
  exact idealNorm_eq_of_log_eq L hJ'.1 hJ'.1 w'.2.1 w.2.1 e

theorem existsPatchingFamily (h3 : ExistsPatchingFamilyOfLowerCodim k) (m : ℕ) (hc : (Y.A ∅).CodimLE m) (hl : ∀ S, (Y.A S).ExistsIdealSeeingOfLowerCodim m) (i : ℕ) :
    (pointwiseCalculus L Fm C Y).toGerm.PrincipalizesFamily i := by
  intro nn K₀ K ψ a' a I s₀ s _ _ ha hK₀ hK hle
  have hM : (0 : ℝ) < ((ψ.num.1.2 * ψ.den.1.2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos ψ.num.2.2 ψ.den.2.2)
  have see2 : ∀ (t : StableModel (Y.A (Desingularization.Patching.cubeVariables i))) (u : LocusPoint (Y.A (Desingularization.Patching.cubeVariables i))),
      u ∈ interior (dominatedLocus t ψ.num) ∩ interior (dominatedLocus t ψ.den) →
      HasNeighborhoodOnLink (Y.A (Desingularization.Patching.cubeVariables i)).F (fun z => (Y.A (Desingularization.Patching.cubeVariables i)).ModelBoundsTaylorNorm t.1 (powIdeal ψ.num.1.1 ψ.den.1.2) z ∧
        (Y.A (Desingularization.Patching.cubeVariables i)).ModelBoundsTaylorNorm t.1 (powIdeal ψ.den.1.1 ψ.num.1.2) z) u.1 := fun t u hu => by
    rw [← interior_inter] at hu
    exact hasNeighborhoodOnLink_of_mem_interior _ _ (fun z hz => ⟨(modelBoundsTaylorNorm_powIdeal_iff L C ψ.num.2.1 ψ.den.2.2).2 hz.1,
      (modelBoundsTaylorNorm_powIdeal_iff L C ψ.den.2.1 ψ.num.2.2).2 hz.2⟩) u hu
  obtain ⟨t₀, t, ht₀, ht⟩ := h3 (Y.A (Desingularization.Patching.cubeVariables i)) m (codim_frame_of_codim_frame_empty Fm Y _ hc) (hl _) nn
    ((fun u : LocusPoint (Y.A (Desingularization.Patching.cubeVariables i)) => u.1) '' K₀) (fun l => (fun u : LocusPoint (Y.A (Desingularization.Patching.cubeVariables i)) => u.1) '' K l)
    (powIdeal ψ.num.1.1 ψ.den.1.2) (powIdeal ψ.den.1.1 ψ.num.1.2) I.1.1 s₀.1 (fun l => (s l).1)
    (a' * _) (a * _) (isStable_powIdeal C ψ.num.2.1 _) (isStable_powIdeal C ψ.den.2.1 _) I.2.1 s₀.2 (fun l => (s l).2)
    (mul_lt_mul_of_pos_right ha hM) (by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (fun l => by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (by rintro _ ⟨u, hu, rfl⟩; exact see2 s₀ u (hK₀ hu))
    (fun l => by rintro _ ⟨u, hu, rfl⟩; exact see2 (s l) u (hK l hu))
    (fun l => by
      rintro _ ⟨u, hu, rfl⟩ hx
      obtain ⟨h1, h2⟩ := hle l ⟨hu, (logNorm_powIdeal_sub_le_iff L ψ.num ψ.den u a).1 hx⟩
      refine ⟨⟨u, h1, rfl⟩, ?_⟩
      have h2' : u ∈ interior (dominatedLocus (s l) (qIdealOfModel s₀) ∩ dominatedLocus s₀ (qIdealOfModel (s l))) := by
        rw [interior_inter]; exact h2
      exact hasNeighborhoodOnLink_of_mem_interior _ _ (fun z hz => hz) u h2')
  have pout : ∀ (s' t' : StableModel (Y.A (Desingularization.Patching.cubeVariables i))) (K' : Set (LocusPoint (Y.A (Desingularization.Patching.cubeVariables i)))),
      (∀ w ∈ (fun u : LocusPoint (Y.A (Desingularization.Patching.cubeVariables i)) => u.1) '' K',
        HasNeighborhoodOnLink (Y.A (Desingularization.Patching.cubeVariables i)).F ((Y.A (Desingularization.Patching.cubeVariables i)).ModelBoundsTaylorNorm t'.1 I.1.1) w ∧
        HasNeighborhoodOnLink (Y.A (Desingularization.Patching.cubeVariables i)).F ((Y.A (Desingularization.Patching.cubeVariables i)).ModelBoundsTaylorNorm t'.1 s'.1) w ∧
        (HasNeighborhoodOnLink (Y.A (Desingularization.Patching.cubeVariables i)).F ((Y.A (Desingularization.Patching.cubeVariables i)).ModelBoundsTaylorNorm s'.1 I.1.1) w →
          HasNeighborhoodOnLink (Y.A (Desingularization.Patching.cubeVariables i)).F ((Y.A (Desingularization.Patching.cubeVariables i)).ModelBoundsTaylorNorm s'.1 t'.1) w)) →
      K' ⊆ interior (dominatedLocus t' I) ∧ K' ⊆ interior (dominatedLocus t' (qIdealOfModel s')) ∧
        K' ∩ interior (dominatedLocus s' I) ⊆ interior (dominatedLocus s' (qIdealOfModel t')) := fun s' t' K' h =>
    ⟨fun u hu => mem_interior_of_hasNeighborhoodOnLink _ _ (fun z hz => hz) u (h u.1 ⟨u, hu, rfl⟩).1,
     fun u hu => mem_interior_of_hasNeighborhoodOnLink _ _ (fun z hz => hz) u (h u.1 ⟨u, hu, rfl⟩).2.1,
     fun u hu => mem_interior_of_hasNeighborhoodOnLink _ _ (fun z hz => hz) u ((h u.1 ⟨u, hu.1, rfl⟩).2.2
       (hasNeighborhoodOnLink_of_mem_interior _ _ (fun z hz => hz) u hu.2))⟩
  refine ⟨⟨t₀, ht₀.1⟩, fun l => ⟨t l, (ht l).1.1⟩, pout s₀ ⟨t₀, ht₀.1⟩ K₀ ht₀.2, fun l =>
    ⟨pout (s l) ⟨t l, (ht l).1.1⟩ (K l) (ht l).1.2, fun u hu => ?_⟩⟩
  have := (ht l).2 u.1 ⟨u, hu.1, rfl⟩ ((logNorm_powIdeal_sub_le_iff L ψ.num ψ.den u a').2 hu.2)
  show u ∈ interior (dominatedLocus (⟨t l, (ht l).1.1⟩ : StableModel _) (qIdealOfModel ⟨t₀, ht₀.1⟩)) ∩
    interior (dominatedLocus (⟨t₀, ht₀.1⟩ : StableModel _) (qIdealOfModel ⟨t l, (ht l).1.1⟩))
  rw [← interior_inter]
  exact mem_interior_of_hasNeighborhoodOnLink _ _ (fun z hz => hz) u this

end Desingularization.SemistableReduction.Cubes.LogNorm
