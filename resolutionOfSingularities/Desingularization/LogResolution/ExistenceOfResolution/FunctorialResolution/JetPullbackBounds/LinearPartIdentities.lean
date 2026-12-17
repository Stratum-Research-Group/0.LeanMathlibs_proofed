import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.MinorEstimates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.PullbackOverCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.UntiltNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmallMoveInvariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.PowerSeriesAdicLimit
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogPartialDerivative
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.LinearPartIdentities
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_mul {n : ℕ} {S : Type u} [CommRing S] {j : S →+* WittVector p O}
    {Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)}
    (hc : ∀ s, MvPowerSeries.constantCoeff (Jg s) = j s) (x y : S)
    (i : Fin n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (x * y) i = j x * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg y i + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg x i * j y := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff
  rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.coeff_single_one_mul, hc, hc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_add {n : ℕ} {S : Type u} [CommRing S]
    (Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)) (x y : S) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (x + y) i = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg x i + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg y i := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff
  rw [map_add, map_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_sum {n : ℕ} {S : Type u} [CommRing S]
    (Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)) {ι : Type*}
    (s : Finset ι) (x : ι → S) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (∑ k ∈ s, x k) i = ∑ k ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (x k) i := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff
  rw [map_sum, map_sum]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix {n n₁ : ℕ} (ι : Fin n ↪ Fin n₁) : Matrix (Fin n) (Fin n₁) (WittVector p O) :=
  Matrix.of fun i i' => if ι i = i' then 1 else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.sum_mul_embeddingMatrix_apply {n n₁ : ℕ} (ι : Fin n ↪ Fin n₁) (x : Fin n → WittVector p O) (i : Fin n) :
    ∑ l, x l * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι l (ι i) = x i := by
  rw [Finset.sum_eq_single i]
  · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix]
  · intro l _ hl
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix, ι.injective.ne hl]
  · simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.sum_mul_embeddingMatrix_eq_zero {n n₁ : ℕ} (ι : Fin n ↪ Fin n₁) (x : Fin n → WittVector p O) {i' : Fin n₁}
    (h : ∀ i, ι i ≠ i') :
    ∑ l, x l * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι l i' = 0 := by
  apply Finset.sum_eq_zero
  intro l _
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix, h l]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.coeff_rename_single {n n₁ : ℕ} (ι : Fin n ↪ Fin n₁) (P : MvPowerSeries (Fin n) (WittVector p O))
    (i' : Fin n₁) :
    MvPowerSeries.coeff (Finsupp.single i' 1) (MvPowerSeries.rename ι P) =
      ∑ i, MvPowerSeries.coeff (Finsupp.single i 1) P * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι i i' := by
  by_cases h : ∃ i, ι i = i'
  · obtain ⟨i, rfl⟩ := h
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.sum_mul_embeddingMatrix_apply, ← Finsupp.embDomain_single, MvPowerSeries.coeff_embDomain_rename]
  · push Not at h
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.sum_mul_embeddingMatrix_eq_zero ι _ h]
    apply MvPowerSeries.coeff_rename_eq_zero
    rintro ⟨x, hx⟩
    have h1 := congrArg (fun y => y i') hx
    simp only [Finsupp.single_eq_same] at h1
    rw [Finsupp.mapDomain_of_notMem_range] at h1
    · exact zero_ne_one h1
    · rintro ⟨i, hi⟩
      exact h i hi

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMap_unique_of_formallyEtale {σ σ' R T : Type*} [CommRing R] [CommRing T] (τ : MvPolynomial σ' ℤ →+* T)
    (hτ : τ.FormallyEtale)
    (J J' : T →+* MvPowerSeries σ R)
    (h1 : (MvPowerSeries.constantCoeff (σ := σ) (R := R)).comp J = MvPowerSeries.constantCoeff.comp J')
    (h2 : J.comp τ = J'.comp τ) : J = J' := by
  let := τ.toAlgebra
  let := (J.comp τ).toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial σ' ℤ) T := hτ
  let G : T →ₐ[MvPolynomial σ' ℤ] MvPowerSeries σ R :=
    { toRingHom := J
      commutes' := fun q => by
        rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra]; rfl }
  let G' : T →ₐ[MvPolynomial σ' ℤ] MvPowerSeries σ R :=
    { toRingHom := J'
      commutes' := fun q => by
        rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra]
        exact (RingHom.congr_fun h2 q).symm }
  have hG : G = G' := by
    refine Algebra.FormallyUnramified.ext_of_iInf (I := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R) _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.iInf_augmentationIdeal_pow_eq_bot
      fun x => ?_
    rw [Ideal.Quotient.eq]
    change MvPowerSeries.constantCoeff (J x - J' x) = 0
    rw [map_sub, ← RingHom.comp_apply MvPowerSeries.constantCoeff J, h1, RingHom.comp_apply, sub_self]
  exact RingHom.ext fun x => AlgHom.congr_fun hG x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMap_pullback {n n₁ : ℕ} {S S₁ : Type u} [CommRing S] [CommRing S₁] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n₁ S₁)
    (φ : S →+* S₁) (ι : Fin n ↪ Fin n₁) (ht : ∀ i, φ (C.coord i) = C₁.coord (ι i)) (hxs : C₁.xs = C.xs.map ι)
    (j : S →+* WittVector p O) (j₁ : S₁ →+* WittVector p O) (hj : j₁.comp φ = j)
    (Jg : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (Jg₁ : S₁ →+* MvPowerSeries (Fin n₁) (WittVector p O)) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg)
    (hG₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C₁ j₁ Jg₁) (s : S) :
    Jg₁ (φ s) = MvPowerSeries.rename ι (Jg s) := by
  have hjs : ∀ s, j₁ (φ s) = j s := fun s => by rw [← hj]; rfl
  have hc1 : (MvPowerSeries.constantCoeff (σ := Fin n₁) (R := WittVector p O)).comp (Jg₁.comp φ) = j := by
    ext s; simp [hG₁.1, hjs]
  have hc2 : (MvPowerSeries.constantCoeff (σ := Fin n₁) (R := WittVector p O)).comp
      ((MvPowerSeries.rename (R := WittVector p O) ι).toRingHom.comp Jg) = j := by
    ext s; simp [MvPowerSeries.constantCoeff_rename, hG.1]
  have hτ : ((MvPowerSeries.rename (R := WittVector p O) ι).toRingHom.comp Jg).comp C.τ =
      (Jg₁.comp φ).comp C.τ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int
        (((MvPowerSeries.rename (R := WittVector p O) ι).toRingHom.comp Jg).comp
        (C.τ.comp MvPolynomial.C)) ((Jg₁.comp φ).comp (C.τ.comp MvPolynomial.C))) r
    · intro i
      have e1 : C.τ (MvPolynomial.X i) = C.coord i := rfl
      simp only [RingHom.comp_apply, e1, ht, hG₁.2, hG.2]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul, AlgHom.commutes,
        MvPowerSeries.rename_X]
      have hν : j₁ (C₁.logCoordOrOne (ι i)) = j (C.logCoordOrOne i) := by
        unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
        have hm : ι i ∈ C₁.xs ↔ i ∈ C.xs := by rw [hxs, Finset.mem_map' ι]
        by_cases hi : i ∈ C.xs
        · rw [if_pos (hm.mpr hi), if_pos hi, ← ht, hjs]
        · rw [if_neg (fun h => hi (hm.mp h)), if_neg hi, map_one, map_one]
      rw [hν, ← ht, hjs]
  have H := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMap_unique_of_formallyEtale C.τ C.etale _ _ (hc2.trans hc1.symm) hτ
  exact (RingHom.congr_fun H s).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_pullback {n n₁ : ℕ} {S S₁ : Type u} [CommRing S] [CommRing S₁] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n₁ S₁)
    (φ : S →+* S₁) (ι : Fin n ↪ Fin n₁) (ht : ∀ i, φ (C.coord i) = C₁.coord (ι i)) (hxs : C₁.xs = C.xs.map ι)
    (j : S →+* WittVector p O) (j₁ : S₁ →+* WittVector p O) (hj : j₁.comp φ = j)
    (Jg : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (Jg₁ : S₁ →+* MvPowerSeries (Fin n₁) (WittVector p O)) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg)
    (hG₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C₁ j₁ Jg₁) (s : S) (i' : Fin n₁) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ (φ s) i' = ∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg s i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι i i' := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMap_pullback C C₁ φ ι ht hxs j j₁ hj Jg Jg₁ hG hG₁ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.coeff_rename_single]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.det_mul_eq_sum_cols {R : Type*} [CommRing R] {m : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (A' : Matrix (Fin m) N R) (C' : Matrix N (Fin m) R) :
    (A' * C').det = ∑ f : Fin m → N, (∏ i, C' (f i) i) * (A'.submatrix id f).det := by
  have h1 : ∀ σ : Equiv.Perm (Fin m), (∏ i, ∑ k, A' (σ i) k * C' k i) =
      ∑ f : Fin m → N, ∏ i, (A' (σ i) (f i) * C' (f i) i) := fun σ => by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.submatrix_apply, id, h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.det_mul_eq_sum_rows {R : Type*} [CommRing R] {m : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (B : Matrix (Fin m) N R) (Z : Matrix N (Fin m) R) :
    (B * Z).det = ∑ σ : Fin m → N, (∏ a, B a (σ a)) * (Z.submatrix σ id).det := by
  rw [← Matrix.det_transpose, Matrix.transpose_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.det_mul_eq_sum_cols]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Matrix.det_transpose (Z.submatrix σ id)]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.untiltNorm_mul_of_mul_self_eq_one (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) {s : WittVector p O} (hs : s * s = 1)
    (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (s * x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x := by
  refine le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_mul_le V ξ s x) ?_
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_mul_le V ξ s (s * x)
  rwa [← mul_assoc, hs, one_mul] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.sign_mul_self {c : ℕ} (σ : Equiv.Perm (Fin c)) :
    ((Equiv.Perm.sign σ : ℤ) : WittVector p O) * ((Equiv.Perm.sign σ : ℤ) : WittVector p O) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.minor_sorted (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) {c n : ℕ}
    (M : Matrix (Fin c) (Fin n) (WittVector p O)) (f : Fin c → Fin n)
    (hf : Function.Injective f) :
    ∃ g : Fin c → Fin n, StrictMono g ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (M.submatrix id f).det = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (M.submatrix id g).det := by
  obtain ⟨g, σ, hg, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.exists_strictMono_comp_perm_of_injective f hf
  refine ⟨g, hg, ?_⟩
  have : M.submatrix id (g ∘ σ) = (M.submatrix id g).submatrix id σ := rfl
  rw [this, Matrix.det_permute', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.untiltNorm_mul_of_mul_self_eq_one V ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.sign_mul_self σ)]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix {m n : ℕ} (v : Fin (m + 1) → WittVector p O)
    (M : Matrix (Fin (m + 1)) (Fin n) (WittVector p O)) (f : Fin m → Fin n) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (WittVector p O) :=
  Matrix.of fun a (k : Fin (m + 1)) =>
    Fin.cases (motive := fun _ => WittVector p O) (v a) (fun k' => M a (f k')) k

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.theta_sorted (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) {m n : ℕ} (v : Fin (m + 1) → WittVector p O)
    (M : Matrix (Fin (m + 1)) (Fin n) (WittVector p O))
    (f : Fin m → Fin n) (hf : Function.Injective f) :
    ∃ g : Fin m → Fin n, StrictMono g ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix v M f).det = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix v M g).det := by
  obtain ⟨g, σ, hg, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.exists_strictMono_comp_perm_of_injective f hf
  refine ⟨g, hg, ?_⟩
  have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix v M (g ∘ σ) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix v M g).submatrix id (Equiv.Perm.decomposeFin.symm (0, σ)) := by
    ext a k
    refine Fin.cases ?_ (fun k' => ?_) k
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix, Equiv.Perm.decomposeFin_symm_apply_zero]
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix, Equiv.Perm.decomposeFin_symm_apply_succ]
  rw [this, Matrix.det_permute', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.untiltNorm_mul_of_mul_self_eq_one V ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.sign_mul_self _)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.det_sub_mem_of_entries {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Ideal R)
    (M M' : Matrix ι ι R) (h : ∀ a b, M a b - M' a b ∈ I) : M.det - M'.det ∈ I := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  exact Ideal.Quotient.eq.mpr (h a b)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.eq_zero_or_eq_zero_of_mul_eq_zero (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {x y : O} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have h' := congrArg V.v h
  rw [map_mul, map_zero] at h'
  rcases mul_eq_zero.mp h' with h1 | h1
  · exact Or.inl (V.eq_zero _ h1)
  · exact Or.inr (V.eq_zero _ h1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.exists_unit_teichmuller_of_untiltNorm_eq (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {c c₁ : O}
    {w w₁ : WittVector p O} (hw : IsUnit w)
    (hw₁ : IsUnit w₁)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p c * w) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p c₁ * w₁)) :
    ∃ U : WittVector p O, IsUnit U ∧
      WittVector.teichmuller p c₁ * w₁ = WittVector.teichmuller p c * w * U := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_teichmuller_mul_unit V hd c hw, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_teichmuller_mul_unit V hd c₁ hw₁] at h
  obtain ⟨e, he⟩ := V.dvd_of_le c₁ c (le_of_eq h.symm)
  obtain ⟨e', he'⟩ := V.dvd_of_le c c₁ (le_of_eq h)
  by_cases hc : c = 0
  · refine ⟨1, isUnit_one, ?_⟩
    rw [he, hc, zero_mul, WittVector.teichmuller_zero]
    ring
  · have h1 : c * (1 - e * e') = 0 := by
      have : c = c * e * e' := by rw [← he, ← he']
      linear_combination this
    have hee : e * e' = 1 := by
      rcases _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.eq_zero_or_eq_zero_of_mul_eq_zero V h1 with h2 | h2
      · exact absurd h2 hc
      · exact (sub_eq_zero.mp h2).symm
    have heu : IsUnit e := IsUnit.of_mul_eq_one e' hee
    refine ⟨WittVector.teichmuller p e * w₁ * ↑hw.unit⁻¹,
      ((heu.map (WittVector.teichmuller p)).mul hw₁).mul (Units.isUnit _), ?_⟩
    rw [he, map_mul]
    have : w * ↑hw.unit⁻¹ = 1 := hw.mul_val_inv
    linear_combination (-(WittVector.teichmuller p c * WittVector.teichmuller p e * w₁)) * this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.exists_teichmuller_form_of_adapted (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {W : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p} {j : χ.S →+* WittVector p O}
    (hp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint V χ j)
    {Tl : χ.S} {k : Fin χ.n} (hk : k ∈ χ.C.xs) {r : ℕ} {v : χ.S} (hv : IsUnit v)
    (hTl : Tl = χ.C.coord k ^ r * v) :
    ∃ (c : O) (w : WittVector p O), IsUnit w ∧ j Tl = WittVector.teichmuller p c * w := by
  obtain ⟨⟨τ₀, hL⟩, -⟩ := hp
  obtain ⟨w, hw, hjt⟩ := hL.1 k hk
  refine ⟨τ₀ k ^ r, w ^ r * j v, (hw.pow r).mul (hv.map j), ?_⟩
  rw [hTl, map_mul, map_pow, hjt, mul_pow, map_pow]
  ring

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.LinearPartIdentities
