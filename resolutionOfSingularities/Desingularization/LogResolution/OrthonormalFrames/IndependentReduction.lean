import Desingularization.LogResolution.OrthonormalFrames.TensorLiftThroughHull
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.DeckTransformations.HullTensorLift

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

theorem exists_supNorm_le_one_algebraicIndependent_reduction [Fact p.Prime] [CharP P p] (Y : DescentLevel p η t j hj κ) (E : BigIsometricExtension k P)
    (S' : TangentModelData p (E.i.comp η) t j) (hBC : IsBaseChange Y.S E S')
    (hK1 : ∀ (r : ℕ) (c : Fin r → E.Q) (h : Fin r → Y.S.M) (h' : Fin r → S'.M),
      (∀ s, (h' s).1 = (h s).1) →
      blockNorm S' hj 0 c h' = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (Y.Hj.ex (h s))))
    (hK2 : ∀ (r : ℕ) (c : Fin r → P) (h' : Fin r → S'.M), (∀ s, c s ∈ Y.Kj) →
      blockNorm S' hj 0 (fun s => E.i (c s)) h' = ‖∑ s, c s * η (h' s)‖)
    (hRadd : ∀ x y : Y.T.KK, Y.T.restrictTaylor (x + y) = Y.T.restrictTaylor x + Y.T.restrictTaylor y)
    (hRmul : ∀ x y : Y.T.KK, Y.T.restrictTaylor (x * y) = Y.T.restrictTaylor x * Y.T.restrictTaylor y)
    (hRnorm : ∀ x : Y.T.KK, Desingularization.NonarchimedeanAnalysis.supNorm (Y.T.restrictTaylor x) = ‖(x : P)‖)
    (hRK' : ∀ x : Y.T.KK, x.1 ∈ Y.T.K' → Y.T.restrictTaylor x = C x.1) :
    ∃ y' : Fin (n - j) → E.Q ⊗[k] Y.S.M, (∀ l, Desingularization.NonarchimedeanAnalysis.supNorm (tensorLiftThroughLevelHull Y E (y' l)) ≤ 1) ∧
      AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (fun l => reduction (tensorLiftThroughFieldHull Y E (y' l))) := by
  classical
  have hiso : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := fun x => E.iso x
  haveI : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) p :=
    charP_of_injective_algebraMap (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)).injective p
  obtain ⟨y, hy1, hg⟩ := Y.T.indep
  have rep : ∀ l, ∃ (N : ℕ) (a : Fin N → Y.T.K') (hh : Fin N → (⊤ : IntermediateField k K)),
      y l = ∑ s, (a s : P) • Y.T.H.ex (hh s) := by
    intro l
    obtain ⟨N, a, g, hg'⟩ := Submodule.mem_span_set'.1 (hy1 l).1
    choose hh hhh using fun s => (g s).2
    refine ⟨N, a, hh, ?_⟩
    rw [← hg']
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hhh s]; rfl
  choose N a hh hrep using rep
  obtain ⟨q, hqdef⟩ : ∃ q, q = p ^ Y.S.a := ⟨_, rfl⟩
  have hq : 0 < q := hqdef ▸ pow_pos (Fact.out : p.Prime).pos _
  have hM : ∀ l s, ((hh l s : K)) ^ q ∈ Y.S.M := fun l s => hqdef ▸ Y.S.pow_mem _
  have frobP : ∀ {ι : Type} (s : Finset ι) (f : ι → P), (∑ i ∈ s, f i) ^ q = ∑ i ∈ s, f i ^ q := by
    intro ι s f; rw [hqdef]; exact sum_pow_char_pow p Y.S.a s f
  have frobS : ∀ {ι : Type} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P),
      (∑ i ∈ s, f i) ^ q = ∑ i ∈ s, f i ^ q := by
    intro ι s f; rw [hqdef]; exact sum_pow_char_pow p Y.S.a s f
  have hS'M : ∀ l s, ((hh l s : K)) ^ q ∈ S'.M := fun l s => by rw [hBC.1]; exact hM l s
  have hYl : ∀ l, ‖∑ s, (a l s : P) * η (hh l s)‖ ≤ 1 := by
    intro l
    let resA : Y.T.KK →+ Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P :=
      { toFun := Y.T.restrictTaylor
        map_zero' := by rw [hRK' 0 (Y.T.K'.zero_mem)]; simp
        map_add' := hRadd }
    set Yl : Y.T.KK := ∑ s, (⟨a l s, Y.T.le₂ (a l s).2⟩ : Y.T.KK) * ⟨η (hh l s), Y.T.L_le _⟩ with hYldef
    have h1 : Y.T.restrictTaylor Yl = y l := by
      rw [hrep l]
      change resA Yl = _
      rw [hYldef, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      change Y.T.restrictTaylor _ = _
      rw [hRmul, hRK' _ (a l s).2, smul_eq_C_mul]
      congr 1
      exact Y.T.lift_L _
    have h2 : ((Yl : Y.T.KK) : P) = ∑ s, (a l s : P) * η (hh l s) := by
      rw [hYldef]; push_cast; rfl
    rw [← h2, ← hRnorm, h1]
    exact (coeffNormLeOne_iff_supNorm_le_one (hasBoundedCoeffs_of_coeffNormLeOne (hy1 l).2)).1 (hy1 l).2
  refine ⟨fun l => ∑ s, E.i ((a l s : P) ^ q) ⊗ₜ[k] (⟨(hh l s : K) ^ q, hM l s⟩ : Y.S.M), ?_, ?_⟩
  · intro l
    rw [tensorLiftThroughLevelHull_sum_tmul, ← hK1 _ _ (fun s => ⟨_, hM l s⟩) (fun s => ⟨_, hS'M l s⟩) (fun s => rfl),
      hK2 _ (fun s => (a l s : P) ^ q) (fun s => ⟨_, hS'M l s⟩)
        (fun s => by
          have : (a l s : P) ^ q ∈ Y.T.K' := Y.T.K'.pow_mem (a l s).2 q
          rw [Y.Kj_eq]; exact (le_sup_left : Y.T.K' ≤ _) this)]
    have e : ∑ s, (a l s : P) ^ q * η ((⟨(hh l s : K) ^ q, hS'M l s⟩ : S'.M) : K) =
        (∑ s, (a l s : P) * η (hh l s)) ^ q := by
      rw [frobP]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_pow, map_pow]
    rw [e, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hYl l)
  · have hΨ2 : ∀ l, tensorLiftThroughFieldHull Y E (∑ s, E.i ((a l s : P) ^ q) ⊗ₜ[k] (⟨(hh l s : K) ^ q, hM l s⟩ : Y.S.M)) =
        MvPowerSeries.map (E.i : P →+* E.Q) (y l ^ q) := by
      intro l
      rw [tensorLiftThroughFieldHull_sum_tmul, hrep l, frobS, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [smul_pow, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, ← map_pow]
      congr 2
    have hr : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (y l) := fun l => by
      rw [hrep l]
      exact isRestricted_finset_sum _ _ fun s _ => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_smul _ (Y.T.H.restr _)
    have hz := algebraicIndependent_reduction_map_pow (E.i : P →+* E.Q) hiso hr (fun l => (hy1 l).2) hg hq
    have e : (fun l => reduction (tensorLiftThroughFieldHull Y E (∑ s, E.i ((a l s : P) ^ q) ⊗ₜ[k]
        (⟨(hh l s : K) ^ q, hM l s⟩ : Y.S.M)))) =
        fun l => reduction (MvPowerSeries.map (E.i : P →+* E.Q) (y l ^ q)) := funext fun l => by rw [hΨ2]
    rw [e]; exact hz

end
end Desingularization.LogResolution.DeckTransformations.HullTensorLift
