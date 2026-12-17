import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NestedConvexSets
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesExpansion

theorem isLinearlyCompact_of_nested (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P]
    (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P) (S : ℕ → Set (GlobalFrames.series j P))
    (hS : ∀ n, (S n).Nonempty ∧ S (n + 1) ⊆ S n) (hint : ∀ n, ∀ f ∈ S n, GlobalFrames.IsIntegral f)
    (hcvx : ∀ n, ∀ f ∈ S n, ∀ g ∈ S n, ∀ h ∈ S n, ∀ c : P, ‖c‖ ≤ 1 → f + c • (g - h) ∈ S n)
    (hcl : ∀ n (f : GlobalFrames.series j P), (∀ T : Finset (Fin j →₀ ℕ), ∃ g ∈ S n, ∀ I ∈ T,
      coeff I g = coeff I f) → f ∈ S n) : (⋂ n, S n).Nonempty := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (Fin j →₀ ℕ)
  let Sc : ℕ → (ℕ → P) → ℕ → Set (GlobalFrames.series j P) := fun N c n =>
    {f | f ∈ S n ∧ ∀ i < N, coeff (e i) f = c i}
  have step : ∀ N (c : ℕ → P), (∀ n, (Sc N c n).Nonempty) →
      ∃ x : P, ∀ n, ∃ f ∈ Sc N c n, coeff (e N) f = x := by
    intro N c hgood
    let Y : ℕ → Set P := fun n => (fun f => coeff (e N) f) '' Sc N c n
    obtain ⟨x, hx⟩ := nonempty_iInter_of_nested hsph Y (fun n => (hgood n).image _)
      (fun n => Set.image_mono fun f hf => ⟨(hS n).2 hf.1, hf.2⟩)
      (fun n => by
        rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩ c' hc'
        refine ⟨f + c' • (g - h), ⟨hcvx n f hf.1 g hg.1 h hh.1 c' hc', fun i hi => ?_⟩, ?_⟩
        · simp only [map_add, coeff_smul, map_sub, hf.2 i hi, hg.2 i hi, hh.2 i hi, sub_self,
            mul_zero, add_zero]
        · simp only [map_add, coeff_smul, map_sub])
      (fun n => by rintro _ ⟨f, hf, rfl⟩; exact hint n f hf.1 _)
    exact ⟨x, fun n => Set.mem_iInter.1 hx n⟩
  choose! nxt hnxt using step
  let cs : ℕ → ℕ → P := fun N => Nat.rec (fun _ => (0 : P))
    (fun N c => Function.update c N (nxt N c)) N
  have cs_succ : ∀ N, cs (N + 1) = Function.update (cs N) N (nxt N (cs N)) := fun N => rfl
  have cs_agree : ∀ N i, i < N → ∀ M, N ≤ M → cs M i = cs N i := by
    intro N i hi M hM
    induction M, hM using Nat.le_induction with
    | base => rfl
    | succ M hStartLe ih => rw [cs_succ, Function.update_of_ne (by omega), ih]
  have good : ∀ N n, (Sc N (cs N) n).Nonempty := by
    intro N
    induction N with
    | zero =>
      intro n
      obtain ⟨f, hf⟩ := (hS n).1
      exact ⟨f, hf, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ N ih =>
      intro n
      obtain ⟨f, hf, hfx⟩ := hnxt N (cs N) ih n
      refine ⟨f, hf.1, fun i hi => ?_⟩
      rw [cs_succ]
      rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h | rfl
      · rw [Function.update_of_ne h.ne, hf.2 i h]
      · rw [Function.update_self, hfx]
  let cf : ℕ → P := fun i => cs (i + 1) i
  have hcf : ∀ N i, i < N → cf i = cs N i := fun N i hi =>
    (cs_agree (i + 1) i (by omega) N hi).symm
  have goodf : ∀ N n, ∃ f ∈ S n, ∀ i < N, coeff (e i) f = cf i := fun N n => by
    obtain ⟨f, hf, hf2⟩ := good N n
    exact ⟨f, hf, fun i hi => by rw [hf2 i hi, hcf N i hi]⟩
  let F : GlobalFrames.series j P := fun I => cf (Function.surjInv he I)
  have hF : ∀ I, coeff I F = cf (Function.surjInv he I) := fun I => rfl
  refine ⟨F, Set.mem_iInter.2 fun n => hcl n F fun T => ?_⟩
  obtain ⟨g, hg, hg2⟩ := goodf (T.sup (Function.surjInv he) + 1) n
  refine ⟨g, hg, fun I hI => ?_⟩
  have hle : Function.surjInv he I ≤ T.sup (Function.surjInv he) := Finset.le_sup hI
  have key := hg2 (Function.surjInv he I) (by omega)
  rw [Function.surjInv_eq he] at key
  rw [key, hF]

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesExpansion
