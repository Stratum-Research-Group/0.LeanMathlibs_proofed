import Desingularization.LogResolution.ContractionFlows.UnitBallCoefficients
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution

section

lemma coeffNormLeOne_one_mvPowerSeries_fin {P : Type u} [NormedField P] {m : ℕ} : Desingularization.LogResolution.AlgClosedValuedFields.CoeffNormLeOne (1 : MvPowerSeries (Fin m) P) :=
  fun I => by rw [coeff_one]; split_ifs <;> simp

lemma coeffNormLeOne_mul_of_isUltrametricDist {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}
    {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.LogResolution.AlgClosedValuedFields.CoeffNormLeOne f) (hg : Desingularization.LogResolution.AlgClosedValuedFields.CoeffNormLeOne g) : Desingularization.LogResolution.AlgClosedValuedFields.CoeffNormLeOne (f * g) := fun I => by
  classical
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one hf hg I
  rwa [one_mul] at this

lemma aeval_monomial_eq_algebraMap_mul_prod {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] {m : ℕ}
    (y : Fin m → S) (β : Fin m →₀ ℕ) (a : R) :
    MvPolynomial.aeval y (MvPolynomial.monomial β a) = algebraMap R S a * ∏ l, y l ^ β l := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
  simp

lemma aeval_eq_sum_algebraMap_mul_prod {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] {m : ℕ}
    (y : Fin m → S) (G : MvPolynomial (Fin m) R) :
    MvPolynomial.aeval y G = ∑ β ∈ G.support, algebraMap R S (G.coeff β) * ∏ l, y l ^ β l := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun β _ => aeval_monomial_eq_algebraMap_mul_prod y β _

lemma coeff_algebraMap_mul {R : Type*} [CommRing R] {σ : Type} (I : σ →₀ ℕ) (a : R)
    (F : MvPowerSeries σ R) : coeff I (algebraMap R (MvPowerSeries σ R) a * F) = a * coeff I F := by
  rw [← Algebra.smul_def, MvPowerSeries.coeff_smul]

theorem exists_norm_coeff_le_aeval_map_of_isometry {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q]
    [IsUltrametricDist Q] (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {m : ℕ}
    (y : Fin m → MvPowerSeries (Fin m) P) (hy : ∀ l, Desingularization.LogResolution.AlgClosedValuedFields.CoeffNormLeOne (y l))
    (hind : ∀ (G : MvPolynomial (Fin m) P) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval y G)‖) :
    ∀ (G : MvPolynomial (Fin m) Q) I, ∃ I',
      ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval (fun l => MvPowerSeries.map i (y l)) G)‖ := by
  classical
  intro G I
  by_cases hI : I ∈ G.support
  swap
  · refine ⟨0, ?_⟩
    rw [MvPolynomial.notMem_support_iff.1 hI, norm_zero]
    exact norm_nonneg _
  set f : (Fin m →₀ ℕ) → (Fin m →₀ ℕ) → P := fun β I' => coeff I' (∏ l, y l ^ β l) with hf
  have hint : ∀ β ∈ G.support, ∀ I', ‖f β I'‖ ≤ 1 := by
    intro β _ I'
    have : Desingularization.LogResolution.AlgClosedValuedFields.CoeffNormLeOne (∏ l, y l ^ β l) := by
      refine Finset.prod_induction _ (fun g => Desingularization.LogResolution.AlgClosedValuedFields.CoeffNormLeOne g) (fun a b ha hb => coeffNormLeOne_mul_of_isUltrametricDist ha hb)
        coeffNormLeOne_one_mvPowerSeries_fin ?_
      intro l _
      induction β l with
      | zero => simpa using coeffNormLeOne_one_mvPowerSeries_fin
      | succ n ih => rw [pow_succ]; exact coeffNormLeOne_mul_of_isUltrametricDist ih (hy l)
    exact this I'
  have horth : RowsOrthonormal G.support f := by
    intro c α hα
    set Gc : MvPolynomial (Fin m) P := ∑ β ∈ G.support, MvPolynomial.monomial β (c β) with hGc
    obtain ⟨I', hI'⟩ := hind Gc α
    refine ⟨I', ?_⟩
    have h1 : Gc.coeff α = c α := by
      rw [hGc, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' G.support α, if_pos hα]
    have h2 : coeff I' (MvPolynomial.aeval y Gc) = ∑ β ∈ G.support, c β * f β I' := by
      rw [hGc, map_sum, map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [aeval_monomial_eq_algebraMap_mul_prod, coeff_algebraMap_mul]
    rw [← h1, ← h2]
    exact hI'
  obtain ⟨I', hI'⟩ := exists_norm_le_norm_sum_map_of_rowsOrthonormal i hi _ G.support f rfl hint horth (fun β => G.coeff β) I hI
  refine ⟨I', ?_⟩
  convert hI' using 2
  rw [aeval_eq_sum_algebraMap_mul_prod, map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [coeff_algebraMap_mul]
  congr 1
  simp only [hf, ← map_pow, ← map_prod, MvPowerSeries.coeff_map]

end

section

lemma mul_mem_span_range {Q : Type u} [Field Q] {σ : Type} {L : Type u} [Ring L] (Ks : Subfield Q)
    (Ψ : L →+* MvPowerSeries σ Q) {a b : MvPowerSeries σ Q}
    (ha : a ∈ Submodule.span Ks (Set.range Ψ)) (hb : b ∈ Submodule.span Ks (Set.range Ψ)) :
    a * b ∈ Submodule.span Ks (Set.range Ψ) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨h', rfl⟩ := hy
      exact Submodule.subset_span ⟨h * h', map_mul _ _ _⟩
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      rw [Subfield.smul_def, mul_smul_comm, ← Subfield.smul_def]
      exact Submodule.smul_mem _ _ hy
  | zero => simp
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul c x _ hx =>
    rw [Subfield.smul_def, smul_mul_assoc, ← Subfield.smul_def]
    exact Submodule.smul_mem _ _ hx

theorem mem_span_range_of_mem_closure {Q : Type u} [Field Q] {σ : Type} {L : Type u} [Ring L] (Ks N : Subfield Q)
    (Lr : Subring Q) (hKs : Ks ≤ N) (hLr : Lr ≤ N.toSubring) (R : N →+* MvPowerSeries σ Q)
    (Ψ : L →+* MvPowerSeries σ Q)
    (hK : ∀ a : N, (a : Q) ∈ Ks → R a = C (a : Q)) (hL : ∀ a : N, (a : Q) ∈ Lr → ∃ h, R a = Ψ h) :
    ∀ w : N, (w : Q) ∈ Subring.closure ((Ks : Set Q) ∪ Lr) → R w ∈ Submodule.span Ks (Set.range Ψ) := by
  have hcl : Subring.closure ((Ks : Set Q) ∪ Lr) ≤ N.toSubring :=
    Subring.closure_le.2 (Set.union_subset (fun x hx => hKs hx) (fun x hx => hLr hx))
  suffices H : ∀ x (hx : x ∈ Subring.closure ((Ks : Set Q) ∪ Lr)),
      R ⟨x, hcl hx⟩ ∈ Submodule.span Ks (Set.range Ψ) by
    intro w hw
    exact H w hw
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · rw [hK ⟨x, hcl (Subring.subset_closure (Or.inl hx))⟩ hx]
      have : (C x : MvPowerSeries σ Q) = (⟨x, hx⟩ : Ks) • Ψ 1 := by
        rw [map_one, Subfield.smul_def, MvPowerSeries.smul_eq_C_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · obtain ⟨h, hh⟩ := hL ⟨x, hcl (Subring.subset_closure (Or.inr hx))⟩ hx
      rw [hh]
      exact Submodule.subset_span ⟨h, rfl⟩
  | zero =>
    have : (⟨0, hcl (zero_mem _)⟩ : N) = 0 := rfl
    rw [this, map_zero]
    exact Submodule.zero_mem _
  | one =>
    have : (⟨1, hcl (one_mem _)⟩ : N) = 1 := rfl
    rw [this, map_one, ← map_one Ψ]
    exact Submodule.subset_span ⟨1, rfl⟩
  | add x y hx hy ihx ihy =>
    have : (⟨x + y, hcl (add_mem hx hy)⟩ : N) = ⟨x, hcl hx⟩ + ⟨y, hcl hy⟩ := rfl
    rw [this, map_add]
    exact Submodule.add_mem _ ihx ihy
  | neg x hx ihx =>
    have : (⟨-x, hcl (neg_mem hx)⟩ : N) = -⟨x, hcl hx⟩ := rfl
    rw [this, map_neg]
    exact Submodule.neg_mem _ ihx
  | mul x y hx hy ihx ihy =>
    have : (⟨x * y, hcl (mul_mem hx hy)⟩ : N) = ⟨x, hcl hx⟩ * ⟨y, hcl hy⟩ := rfl
    rw [this, map_mul]
    exact mul_mem_span_range Ks Ψ ihx ihy

end

end Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution
