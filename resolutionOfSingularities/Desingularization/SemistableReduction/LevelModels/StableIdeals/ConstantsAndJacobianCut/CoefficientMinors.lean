import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.MinimalGeneratorsAndMinors
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelSubrings.CoefficientMinors
universe u
variable {R₀ K K' : Type u} [CommRing R₀] [Field K] [Algebra R₀ K] [Field K'] [Algebra R₀ K']

theorem det_of_sum_smul {c : ℕ} {n : Fin c → ℕ} (r : ∀ i, Fin (n i) → K') (α : ∀ i, Fin (n i) → Fin c → K') :
    (Matrix.of fun i => ∑ k, r i k • α i k).det = ∑ κ : (∀ i, Fin (n i)), (∏ i, r i (κ i)) * (Matrix.of fun i => α i (κ i)).det := by
  classical
  have h := (Matrix.detRowAlternating (R := K') (n := Fin c)).toMultilinearMap.map_sum (fun i (k : Fin (n i)) => r i k • α i k)
  refine Eq.trans h (Finset.sum_congr rfl fun κ _ => ?_)
  exact (Matrix.detRowAlternating (R := K') (n := Fin c)).toMultilinearMap.map_smul_univ (fun i => r i (κ i)) (fun i => α i (κ i))

variable {ξ : Subalgebra R₀ K} {ρ : ξ →ₐ[R₀] K'} {c : ℕ} {y : Fin c → K}

theorem coef_sum {n : ℕ} (q : Fin n → ξ) (γ : Fin n → K) (α : Fin n → Fin c → K') (h : ∀ k, HasReducedCoefficients ρ y (γ k) (α k)) :
    HasReducedCoefficients ρ y (∑ k, (q k : K) * γ k) (∑ k, ρ (q k) • α k) := by
  choose g hg hα using h
  refine ⟨fun l => ∑ k, q k * g k l, ?_, fun l => ?_⟩
  · simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hg k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, hα]

theorem minors_mono {I J : Set K} (h : I ⊆ J) : coefficientMinors ρ y I ⊆ coefficientMinors ρ y J := by
  rintro δ ⟨f, a, hfa, rfl⟩
  exact ⟨f, a, fun i => ⟨h (hfa i).1, (hfa i).2⟩, rfl⟩

theorem minors_subset_span (hρ : IsResidueMap ξ ρ) (hy : IsMinimalGenerators ξ y) (P : Subalgebra R₀ K) (hP : P ≤ ξ) (S : Subalgebra R₀ K')
    (hS : ∀ p : ξ, (p : K) ∈ P → ρ p ∈ S) (G : Set K) (hG : G ⊆ nonUnits ξ) {I : Set K} (hI : I ⊆ Submodule.span P G) :
    coefficientMinors ρ y I ⊆ Submodule.span S (coefficientMinors ρ y G) := by
  rintro δ ⟨f, a, hfa, rfl⟩
  have h1 : ∀ i, ∃ (n : ℕ) (p : Fin n → P) (γ : Fin n → G), ∑ k, p k • (γ k : K) = f i := fun i =>
    Submodule.mem_span_set'.1 (hI (hfa i).1)
  choose n p γ hsum using h1
  have hα : ∀ i k, ∃ a, HasReducedCoefficients ρ y (γ i k : K) a := fun i k => exists_coef hy (hG (γ i k).2)
  choose α hα using hα
  have hrow : ∀ i, a i = ∑ k, ρ ⟨p i k, hP (p i k).2⟩ • α i k := fun i => by
    refine coef_unique hρ hy (hfa i).2 ?_
    rw [← hsum i]
    exact coef_sum (fun k => (⟨p i k, hP (p i k).2⟩ : ξ)) (fun k => (γ i k : K)) (α i) (hα i)
  have hm : Matrix.of a = Matrix.of fun i => ∑ k, ρ ⟨p i k, hP (p i k).2⟩ • α i k := by
    congr 1; funext i; exact hrow i
  rw [hm, det_of_sum_smul]
  refine Submodule.sum_mem _ fun κ _ => ?_
  have hmem : (∏ i, ρ ⟨p i (κ i), hP (p i (κ i)).2⟩) ∈ S := S.prod_mem fun i _ => hS _ (p i (κ i)).2
  have := Submodule.smul_mem (Submodule.span S (coefficientMinors ρ y G)) (⟨_, hmem⟩ : S)
    (Submodule.subset_span (⟨fun i => (γ i (κ i) : K), fun i => α i (κ i), fun i => ⟨(γ i (κ i)).2, hα i (κ i)⟩, rfl⟩ :
      (Matrix.of fun i => α i (κ i)).det ∈ coefficientMinors ρ y G))
  rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem minors_finite (hρ : IsResidueMap ξ ρ) (hy : IsMinimalGenerators ξ y) {G : Set K} (hfin : G.Finite) (hG : G ⊆ nonUnits ξ) : (coefficientMinors ρ y G).Finite := by
  have := hfin.to_subtype
  have hα : ∀ γ : G, ∃ a, HasReducedCoefficients ρ y (γ : K) a := fun γ => exists_coef hy (hG γ.2)
  choose α hα using hα
  refine (Set.finite_range fun f : Fin c → G => (Matrix.of fun i => α (f i)).det).subset ?_
  rintro δ ⟨f, a, hfa, rfl⟩
  refine ⟨fun i => ⟨f i, (hfa i).1⟩, ?_⟩
  show (Matrix.of fun i => α ⟨f i, (hfa i).1⟩).det = (Matrix.of a).det
  congr 2; funext i
  exact coef_unique hρ hy (hα _) (hfa i).2

section
variable {R₁ Ks Ks' : Type u} [CommRing R₁] [Field Ks] [Algebra R₁ Ks] [Field Ks'] [Algebra R₁ Ks']
  {ξs : Subalgebra R₁ Ks} {ρs : ξs →ₐ[R₁] Ks'} {ys : Fin c → Ks} (ι : Ks →+* K) (ι' : Ks' →+* K')
  (hm : ∀ x : ξs, ι x ∈ ξ) (tie : ∀ x : ξs, ι' (ρs x) = ρ ⟨ι x, hm x⟩)
include tie

theorem coef_map {φ : Ks} {a : Fin c → Ks'} (h : HasReducedCoefficients ρs ys φ a) : HasReducedCoefficients ρ (fun l => ι (ys l)) (ι φ) (fun l => ι' (a l)) := by
  obtain ⟨g, hg, ha⟩ := h
  exact ⟨fun l => ⟨ι (g l), hm (g l)⟩, by rw [hg, map_sum]; simp only [map_mul], fun l => by show ι' (a l) = ρ ⟨ι (g l), hm (g l)⟩; rw [ha, tie]⟩

theorem image_minors_subset_minors_map (Is : Set Ks) : ι' '' coefficientMinors ρs ys Is ⊆ coefficientMinors ρ (fun l => ι (ys l)) (ι '' Is) := by
  rintro _ ⟨δ, ⟨f, a, hfa, rfl⟩, rfl⟩
  refine ⟨fun i => ι (f i), fun i l => ι' (a i l), fun i => ⟨⟨f i, (hfa i).1, rfl⟩, coef_map ι ι' hm tie (hfa i).2⟩, ?_⟩
  rw [RingHom.map_det]; rfl

theorem minors_map_subset_image_minors (hρ : IsResidueMap ξ ρ) (hy : IsMinimalGenerators ξ (fun l => ι (ys l))) (hys : IsMinimalGenerators ξs ys) {Is : Set Ks} (hIs : Is ⊆ nonUnits ξs) :
    coefficientMinors ρ (fun l => ι (ys l)) (ι '' Is) ⊆ ι' '' coefficientMinors ρs ys Is := by
  rintro δ ⟨f, a, hfa, rfl⟩
  have h1 : ∀ i, ∃ φ ∈ Is, ι φ = f i := fun i => (hfa i).1
  choose φ hφ hφf using h1
  have h2 : ∀ i, ∃ b, HasReducedCoefficients ρs ys (φ i) b := fun i => exists_coef hys (hIs (hφ i))
  choose b hb using h2
  refine ⟨(Matrix.of b).det, ⟨φ, b, fun i => ⟨hφ i, hb i⟩, rfl⟩, ?_⟩
  rw [RingHom.map_det]
  congr 1
  ext i l
  have := coef_unique hρ hy (hfa i).2 (hφf i ▸ coef_map ι ι' hm tie (hb i))
  exact (congrFun this l).symm
end

end Desingularization.SemistableReduction.LevelSubrings.CoefficientMinors
