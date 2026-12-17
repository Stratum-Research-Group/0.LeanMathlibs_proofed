import Desingularization.SemistableReduction.SncBlowups.DeterminantCoefficients
open scoped BigOperators
open MvPowerSeries Finset
namespace Desingularization.SemistableReduction.SingularLocusIdeals.JacobianFailureLocusIsStable
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def jacobianMinors (I : Set K) (c : ℕ) {n : ℕ} (D : Fin n → Derivation k K K) : Set K :=
  {x | ∃ (g : Fin c → K) (ψ : Fin c → Fin n), (∀ i, g i ∈ I) ∧ x = (Matrix.of fun i l => D (ψ l) (g i)).det}

theorem det_mem (S : Subalgebra k K) {c : ℕ} (A : Matrix (Fin c) (Fin c) K) (h : ∀ i j, A i j ∈ S) :
    A.det ∈ S := by
  rw [Matrix.det_apply]
  refine Subalgebra.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  exact Subalgebra.zsmul_mem _ (Subalgebra.prod_mem _ fun i _ => h _ _) _

theorem coe_det (S : Subalgebra k K) {c : ℕ} (Mr : Matrix (Fin c) (Fin c) S) :
    ((Mr.det : S) : K) = (Matrix.of fun i j => (Mr i j : K)).det := by
  rw [show ((Mr.det : S) : K) = S.val.toRingHom Mr.det from rfl, RingHom.map_det]; rfl

theorem spanIn_subset_nonUnits (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {S : Set K} (hS : S ⊆ Desingularization.LogRegularModels.nonUnits R) :
    Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.nonUnits R := by
  rw [← hB.nonU_add hR]; exact Submodule.span_mono hS

theorem jacobianMinors_subset_nonUnits {R : Subalgebra k K} {I : Set K} {c n : ℕ} {D : Fin n → Derivation k K K}
    (hDR : ∀ m, ∀ g ∈ R, D m g ∈ R) (hI : I ⊆ R) (hJ : ¬ SatisfiesJacobianCriterion R I c) : jacobianMinors I c D ⊆ Desingularization.LogRegularModels.nonUnits R := by
  rintro x ⟨g, ψ, hg, rfl⟩
  refine ⟨det_mem R _ fun i l => hDR _ _ (hI (hg i)), fun hU => hJ ⟨g, fun l => D (ψ l), hg,
    fun l => hDR (ψ l), hU⟩⟩

theorem jacobian_det_eq_sum_of_isEtaleCoordinates {R : Subalgebra k K} {c n : ℕ} {t : Fin n → K} {D : Fin n → Derivation k K K}
    (hC : IsEtaleCoordinates R t D) (D' : Fin c → Derivation k K K) (y : Fin c → K) :
    (Matrix.of fun i l => D' l (y i)).det =
      ∑ ψ : Fin c → Fin n, (∏ l, D' l (t (ψ l))) * (Matrix.of fun i l => D (ψ l) (y i)).det := by
  have h : ∀ l i, D' l (y i) = ∑ m, D' l (t m) * D m (y i) := by
    intro l i
    have := hC.2.2.2 K (AlgHom.id k K) (D' l).toLinearMap
      (fun f g => by simp [Derivation.leibniz, smul_eq_mul]) (y i)
    simpa [mul_comm] using this
  simp_rw [h]
  exact det_of_sum_mul_eq_sum (fun l m => D' l (t m)) (fun i m => D m (y i))

theorem not_satisfiesJacobianCriterion_spanIn (hB : SubalgebraSpectrumProperties k) {R R₁ : Subalgebra k K} {I : Set K} {c n : ℕ} {t : Fin n → K}
    {D : Fin n → Derivation k K K} (hC : IsEtaleCoordinates R t D) (hloc : IsLocalSubalgebra R₁) (hRR₁ : R ≤ R₁)
    (hG : jacobianMinors I c D ⊆ Desingularization.LogRegularModels.nonUnits R₁) (hI : I ⊆ Desingularization.LogRegularModels.nonUnits R₁) : ¬ SatisfiesJacobianCriterion R₁ (Desingularization.LogRegularModels.spanIn R₁ I) c := by
  classical
  rintro ⟨g, D', hg, hD', hU⟩
  have : IsLocalRing R₁ := (hB.loc_iff).1 hloc
  have hres : ∀ y : R₁, IsLocalRing.residue R₁ y = 0 ↔ (y : K) ∈ Desingularization.LogRegularModels.nonUnits R₁ := by
    intro y
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]
    exact ⟨fun h => ⟨y.2, h⟩, fun h => h.2⟩
  have hspan : ∀ x ∈ Desingularization.LogRegularModels.spanIn R₁ I, x ∈ Desingularization.LogRegularModels.nonUnits R₁ := spanIn_subset_nonUnits hB hloc hI
  let Dr : Fin c → R₁ → R₁ := fun l y => ⟨D' l y, hD' l y y.2⟩
  let vec : R₁ → (Fin c → IsLocalRing.ResidueField R₁) := fun y l => IsLocalRing.residue R₁ (Dr l y)
  let G : Set (Fin c → IsLocalRing.ResidueField R₁) := vec '' {y : R₁ | (y : K) ∈ I}
  have hA : ∀ x (hx : x ∈ Desingularization.LogRegularModels.spanIn R₁ I), vec ⟨x, (hspan x hx).1⟩ ∈ Submodule.span (IsLocalRing.ResidueField R₁) G := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨_, hx, rfl⟩
    | zero =>
      convert Submodule.zero_mem _
      funext l
      simp only [vec, Dr, map_zero, Pi.zero_apply]
      rw [show (⟨0, _⟩ : R₁) = 0 from rfl, map_zero]
    | add x y hx hy ihx ihy =>
      convert Submodule.add_mem _ ihx ihy using 1
      funext l
      simp only [vec, Dr, Pi.add_apply]
      rw [← map_add]; congr 1; ext; simp
    | smul a x hx ihx =>
      have h0 : IsLocalRing.residue R₁ ⟨x, (hspan x hx).1⟩ = 0 := (hres _).2 (hspan x hx)
      convert Submodule.smul_mem _ (IsLocalRing.residue R₁ a) ihx using 1
      funext l
      simp only [vec, Dr, Pi.smul_apply, smul_eq_mul]
      have e : (⟨D' l (a • x), hD' l _ (hspan _ (Submodule.smul_mem _ a hx)).1⟩ : R₁) =
          a * ⟨D' l x, hD' l x (hspan x hx).1⟩ + ⟨x, (hspan x hx).1⟩ * ⟨D' l a, hD' l a a.2⟩ := by
        ext; simp [Subalgebra.smul_def, Derivation.leibniz, smul_eq_mul]
      rw [e, map_add, map_mul, map_mul, h0, zero_mul, add_zero]
  let F := (Matrix.detRowAlternating (R := IsLocalRing.ResidueField R₁) (n := Fin c)).toMultilinearMap
  have hdet : ∀ y : Fin c → R₁, F (fun i => vec (y i)) =
      IsLocalRing.residue R₁ (Matrix.of fun i l => Dr l (y i)).det := by
    intro y
    rw [RingHom.map_det]; rfl
  have h0 : ∀ x : Fin c → (Fin c → IsLocalRing.ResidueField R₁), (∀ i, x i ∈ G) → F x = 0 := by
    intro x hx
    choose y hy hyx using hx
    have : x = fun i => vec (y i) := funext fun i => (hyx i).symm
    rw [this, hdet, hres, coe_det]
    simp only [Matrix.of_apply, Dr]
    rw [jacobian_det_eq_sum_of_isEtaleCoordinates hC D' (fun i => (y i : K))]
    refine spanIn_subset_nonUnits hB hloc (S := Desingularization.LogRegularModels.nonUnits R₁) le_rfl ?_
    refine Submodule.sum_mem _ fun ψ _ => ?_
    have hp : (∏ l, D' l (t (ψ l))) ∈ R₁ :=
      Subalgebra.prod_mem _ fun l _ => hD' l _ (hRR₁ (hC.1 (ψ l)))
    have hg' : (Matrix.of fun i l => D (ψ l) ((y i : K))).det ∈ Desingularization.LogRegularModels.nonUnits R₁ := hG ⟨_, ψ, hy, rfl⟩
    have := Submodule.smul_mem (Submodule.span R₁ (Desingularization.LogRegularModels.nonUnits R₁)) (⟨_, hp⟩ : R₁) (Submodule.subset_span hg')
    simpa [Subalgebra.smul_def] using this
  have hz := multilinearMap_eq_zero_of_mem_span F G h0 (fun i => vec ⟨g i, (hspan _ (hg i)).1⟩) (fun i => hA _ (hg i))
  rw [hdet, hres, coe_det] at hz
  exact hz.2 (by simpa [Dr] using hU)

end Desingularization.SemistableReduction.SingularLocusIdeals.JacobianFailureLocusIsStable
