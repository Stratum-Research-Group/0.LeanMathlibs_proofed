import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierDecomposition
open scoped NNReal Topology
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Filter

universe u
namespace Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma isAdmissibleSubst_of_isAutFixingOrigin {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : IsAutFixingOrigin v) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 v :=
  isAdmissibleSubst_zero_iff.2 fun m => ⟨(hv.1.1 m).1, hv.2 m⟩

lemma exists_inverse_of_isAutFixingOrigin {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : IsAutFixingOrigin v) : ∃ u : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 u ∧
    (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp v (u m) = X m) ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp u (v m) = X m := by
  obtain ⟨σ', hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hv.1
  have h0 : ∀ m, constantCoeff (σ' m) = 0 := fun m => by
    have := constantCoeff_comp (isAdmissibleSubst_of_isAutFixingOrigin hv) (f := σ' m) (HasIntegralCoeffs.hasBoundedCoeffs (hσ.1 m).1)
    rw [h1, constantCoeff_X] at this
    exact this.symm
  exact ⟨σ', isAdmissibleSubst_zero_iff.2 fun m => ⟨(hσ.1 m).1, h0 m⟩, h1, h2⟩

lemma hasIntegralCoeffs_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := fun I => by
  simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_comp hτ le_rfl zero_le_one zero_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_exponent_zero_of_norm_coeff_le (ρ := 0) hf) I

lemma comp_sum {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {ι : Type*} (s : Finset ι) (F : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hF : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F i)) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ i ∈ s, F i) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ le_rfl zero_lt_one (hF b) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => hF i), ih]

lemma comp_pow {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (n : ℕ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f ^ n) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f ^ n := by
  induction n with
  | zero => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one]
  | succ n ih => rw [pow_succ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hτ le_rfl zero_lt_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf n) hf, ih, pow_succ]

lemma comp_sub {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f - g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g := by
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ le_rfl zero_lt_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) hg
  rw [sub_add_cancel] at this
  rw [this]
  ring

lemma comp_comp {w u : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w) (hu : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 u) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (u m)) f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f) :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hw hu le_rfl zero_lt_one hf).symm

lemma isAdmissibleSubst_comp {w u : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w) (hu : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 u) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (u m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_comp hw hu le_rfl zero_le_one

def IsPullbackIsometry (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop := ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp w g) = Desingularization.NonarchimedeanAnalysis.supNorm g

lemma isPullbackIsometry_comp {w u : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w) (hu : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 u) (h1 : IsPullbackIsometry w) (h2 : IsPullbackIsometry u) :
    IsPullbackIsometry fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (u m) := fun g hg => by
  rw [comp_comp hw hu hg, h1 _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one hg), h2 g hg]

lemma isPullbackIsometry_of_isAutFixingOrigin {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : IsAutFixingOrigin v) : IsPullbackIsometry v := fun g hg => by
  obtain ⟨u, hu, _, h2⟩ := exists_inverse_of_isAutFixingOrigin hv
  refine le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le (isAdmissibleSubst_of_isAutFixingOrigin hv) le_rfl zero_le_one hg) ?_
  have e : Desingularization.NonarchimedeanAnalysis.Polydisc.comp u (Desingularization.NonarchimedeanAnalysis.Polydisc.comp v g) = g := by
    rw [← comp_comp hu (isAdmissibleSubst_of_isAutFixingOrigin hv) hg, funext h2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  conv_lhs => rw [← e]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hu le_rfl zero_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (isAdmissibleSubst_of_isAutFixingOrigin hv) le_rfl zero_le_one hg)

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

def IsPullbackOrthonormalBasis (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) {ι : Type} [Fintype ι] (bas : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  (∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (bas i)) ∧
  (∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ c : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) ∧ f = ∑ i, Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (c i) * bas i) ∧
  ∀ c : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (c i') * bas i')

lemma isPullbackOrthonormalBasis_reindex {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    {bas : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : IsPullbackOrthonormalBasis w bas) : IsPullbackOrthonormalBasis w (bas ∘ e.symm) := by
  refine ⟨fun i => h.1 _, fun f hf => ?_, fun c hc i => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := h.2.1 f hf
    refine ⟨c ∘ e.symm, fun i => hc _, ?_⟩
    exact (Equiv.sum_comp e.symm (fun i => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (c i) * bas i)).symm
  · have := h.2.2 (c ∘ e) (fun i => hc _) (e.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    refine this.trans (le_of_eq ?_)
    rw [← Equiv.sum_comp e (fun i' => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (c i') * (bas ∘ e.symm) i')]
    simp

lemma isPullbackOrthonormalBasis_comp {w u : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w) (hu : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 u) {ι ι' : Type} [Fintype ι]
    [Fintype ι'] {b : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {b' : ι' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h1 : IsPullbackOrthonormalBasis w b) (h2 : IsPullbackOrthonormalBasis u b') :
    IsPullbackOrthonormalBasis (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (u m)) (fun k : ι × ι' => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (b' k.2) * b k.1) := by
  classical
  have hb' : ∀ i', Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (b' i') := fun i' => HasIntegralCoeffs.hasBoundedCoeffs (h2.1 i')
  have expand : ∀ c : ι × ι' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ k, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c k)) →
      ∑ k : ι × ι', Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (u m)) (c k) * (Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (b' k.2) * b k.1) =
        ∑ i, Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (∑ i', Desingularization.NonarchimedeanAnalysis.Polydisc.comp u (c (i, i')) * b' i') * b i := by
    intro c hc
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbd : ∀ i', Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u (c (i, i')) * b' i') := fun i' =>
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one (hc _)) (hb' i')
    rw [comp_sum hw _ _ hbd, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hw le_rfl zero_lt_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one (hc _)) (hb' i'),
      comp_comp hw hu (hc _)]
    ring
  refine ⟨fun k => hasIntegralCoeffs_mul (hasIntegralCoeffs_comp hw (h2.1 _)) (h1.1 _), fun f hf => ?_, fun c hc k => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := h1.2.1 f hf
    choose c' hc' hce using fun i => h2.2.1 (c i) (hc i)
    refine ⟨fun k => c' k.1 k.2, fun k => hc' _ _, ?_⟩
    rw [expand _ (fun k => hc' _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hce i]
  · rw [expand c hc]
    have hC : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ i', Desingularization.NonarchimedeanAnalysis.Polydisc.comp u (c (i, i')) * b' i') := fun i =>
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i' _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one (hc _)) (hb' i')
    exact (h2.2.2 (fun i' => c (k.1, i')) (fun i' => hc _) k.2).trans
      (h1.2.2 (fun i => ∑ i', Desingularization.NonarchimedeanAnalysis.Polydisc.comp u (c (i, i')) * b' i') hC k.1)

lemma isPullbackOrthonormalBasis_one_of_isAutFixingOrigin {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : IsAutFixingOrigin v) : IsPullbackOrthonormalBasis v (fun _ : Unit => (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
  obtain ⟨u, hu, h1, h2⟩ := exists_inverse_of_isAutFixingOrigin hv
  refine ⟨fun _ => hasIntegralCoeffs_one, fun f hf => ⟨fun _ => Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f, fun _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one hf, ?_⟩,
    fun c hc i => ?_⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton, mul_one]
    rw [← comp_comp (isAdmissibleSubst_of_isAutFixingOrigin hv) hu hf, funext h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  · simp only [Finset.univ_unique, Finset.sum_singleton, mul_one]
    exact (isPullbackIsometry_of_isAutFixingOrigin hv (c i) (hc i)).ge.trans (le_of_eq (by rfl))

end

end Desingularization.LogResolution.FiberSystems.ArtinSchreierTower
