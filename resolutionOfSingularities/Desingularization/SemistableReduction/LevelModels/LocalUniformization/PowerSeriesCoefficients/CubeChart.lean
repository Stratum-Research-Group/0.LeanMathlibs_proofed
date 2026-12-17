import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LaurentMonomialIndependence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralOverEtaleInclusion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators TensorProduct
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def adjoinChartVars (i : K →ₐ[k] K') (A1 : Subalgebra vk.integer K) {m : ℕ} (v : Fin m → K') : Subalgebra vk.integer K' :=
  Algebra.adjoin vk.integer ((A1.map (i.restrictScalars vk.integer) : Set K') ∪ Set.range v)

def cubeChart (i : K →ₐ[k] K') (A1 : Subalgebra vk.integer K) {r m : ℕ} (e : Fin r → Kˣ) (v : Fin m → K') (hv0 : ∀ b, v b ≠ 0)
    (Q : Set (k × (Fin r → ℤ))) (a : k × (Fin r → ℤ)) (N : Fin m → ℕ) : Subalgebra vk.integer K' :=
  Algebra.adjoin vk.integer ((adjoinChartVars i A1 v : Set K') ∪ {f | ∃ q ∈ cubeMonoid Q a N, f = monomialTerm (appendVarUnits i e v hv0) q})

theorem tensor_normalForm_of_away (P L : Subalgebra vk.integer K') (hPL : P ≤ L) (s : K') (hs : s ∈ P) (hs0 : s ≠ 0) (hsL : s⁻¹ ∈ L)
    (hsh : ∀ l ∈ L, ∃ n : ℕ, s ^ n * l ∈ P) {X : Type*} [AddCommGroup X] [Module P X] :
    letI := (Subalgebra.inclusion hPL).toRingHom.toAlgebra
    ∀ t : L ⊗[P] X, ∃ (n : ℕ) (x : X), t = (⟨s⁻¹ ^ n, L.pow_mem hsL n⟩ : L) ⊗ₜ[P] x := by
  let _ := (Subalgebra.inclusion hPL).toRingHom.toAlgebra
  letI : IsScalarTower P P L := IsScalarTower.left P
  letI : IsScalarTower P P X := IsScalarTower.left P
  letI : TensorProduct.CompatibleSMul P P L X := TensorProduct.CompatibleSMul.isScalarTower
  have hsi : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by rw [TensorProduct.tmul_zero]⟩
  | tmul l x =>
    obtain ⟨n, hnl⟩ := hsh l l.2
    let p : P := ⟨s ^ n * l, hnl⟩
    have hl : l = p • (⟨s⁻¹ ^ n, L.pow_mem hsL n⟩ : L) := by
      apply Subtype.ext
      rw [Algebra.smul_def, MulMemClass.coe_mul, HomogeneousComponents.algebraMap_inclusion_apply]
      change (l : K') = s ^ n * l * s⁻¹ ^ n
      rw [mul_right_comm, ← mul_pow, hsi, one_pow, one_mul]
    refine ⟨n, p • x, ?_⟩
    rw [hl, TensorProduct.smul_tmul]
  | add t1 t2 h1 h2 =>
    obtain ⟨n1, x1, rfl⟩ := h1
    obtain ⟨n2, x2, rfl⟩ := h2
    let m1 : P := ⟨s ^ n1, P.pow_mem hs n1⟩
    let m2 : P := ⟨s ^ n2, P.pow_mem hs n2⟩
    have e1 : (⟨s⁻¹ ^ n1, L.pow_mem hsL n1⟩ : L) = m2 • (⟨s⁻¹ ^ (n1 + n2), L.pow_mem hsL (n1 + n2)⟩ : L) := by
      apply Subtype.ext
      rw [Algebra.smul_def, MulMemClass.coe_mul, HomogeneousComponents.algebraMap_inclusion_apply]
      change s⁻¹ ^ n1 = s ^ n2 * s⁻¹ ^ (n1 + n2)
      rw [pow_add, mul_left_comm, ← mul_pow, hsi, one_pow, mul_one]
    have e2 : (⟨s⁻¹ ^ n2, L.pow_mem hsL n2⟩ : L) = m1 • (⟨s⁻¹ ^ (n1 + n2), L.pow_mem hsL (n1 + n2)⟩ : L) := by
      apply Subtype.ext
      rw [Algebra.smul_def, MulMemClass.coe_mul, HomogeneousComponents.algebraMap_inclusion_apply]
      change s⁻¹ ^ n2 = s ^ n1 * s⁻¹ ^ (n1 + n2)
      rw [pow_add, ← mul_assoc, ← mul_pow, hsi, one_pow, one_mul]
    refine ⟨n1 + n2, m2 • x1 + m1 • x2, ?_⟩
    rw [e1, e2, TensorProduct.smul_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_add]

theorem isAffineChart_adjoin_monomialTerms_of_isEtaleInclusion (hB : SpecLocalizationProperties vk) {r c d : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (W : Fin d → K') (Q' : Set (k × (Fin r → ℤ)))
    (hQ' : IsPolytopeMonoid vk Q') (hLI : LogMonomialsLinearIndependent (k := k) e Q' y W) (P B : Subalgebra vk.integer K') (hPB : P ≤ B)
    (hEB : IsEtaleInclusion P B hPB) (hchB : GlobalPrincipalization.IsAffineChart B) (hPP' : P ≤ monoidTermAlgebra (vk := vk) e Q' y W) (hy : ∀ j, y j ∈ B) (hW : ∀ j, W j ∈ B)
    (s : K') (hsP : s ∈ P) (hs0 : s ≠ 0) (hsL : s⁻¹ ∈ monoidTermAlgebra (vk := vk) e Set.univ y W)
    (hsh : ∀ l ∈ monoidTermAlgebra (vk := vk) e Set.univ y W, ∃ n : ℕ, s ^ n * l ∈ P)
    (haway : Algebra.adjoin vk.integer ((B : Set K') ∪ {f | ∃ q ∈ Q', f = monomialTerm e q}) ≤ away B s)
    (hFG : (Algebra.adjoin vk.integer ((B : Set K') ∪ {f | ∃ q ∈ Q', f = monomialTerm e q})).FG) :
    GlobalPrincipalization.IsAffineChart (Algebra.adjoin vk.integer ((B : Set K') ∪ {f | ∃ q ∈ Q', f = monomialTerm e q})) ∧
      ∃ h : monoidTermAlgebra (vk := vk) e Q' y W ≤ Algebra.adjoin vk.integer ((B : Set K') ∪ {f | ∃ q ∈ Q', f = monomialTerm e q}),
        IsEtaleInclusion (monoidTermAlgebra (vk := vk) e Q' y W) (Algebra.adjoin vk.integer ((B : Set K') ∪ {f | ∃ q ∈ Q', f = monomialTerm e q})) h := by
  have hLtop := HomogeneousComponents.linearIndependent_monomial_of_logMonomialsLinearIndependent e Q' y W hLI
  have hP'L := HomogeneousComponents.monoidTermAlgebra_mono (vk := vk) e (Q := Q') y W (Set.subset_univ _)
  have hPL := hPP'.trans hP'L
  have hAA' : B ≤ Algebra.adjoin vk.integer ((B : Set K') ∪ {f | ∃ q ∈ Q', f = monomialTerm e q}) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hP'A' : monoidTermAlgebra (vk := vk) e Q' y W ≤ Algebra.adjoin vk.integer ((B : Set K') ∪ {f | ∃ q ∈ Q', f = monomialTerm e q}) := by
    apply Algebra.adjoin_le
    rintro x ((⟨q, hq, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)
    · exact hAA' (hy j)
    · exact hAA' (hW j)
  have hgen : ∀ x ∈ Algebra.adjoin vk.integer ((B : Set K') ∪ {f | ∃ q ∈ Q', f = monomialTerm e q}),
      x ∈ Algebra.adjoin vk.integer ((B : Set K') ∪ monoidTermAlgebra (vk := vk) e Q' y W) := by
    intro x hx
    refine (Algebra.adjoin_le ?_ : Algebra.adjoin vk.integer ((B : Set K') ∪ {f | ∃ q ∈ Q', f = monomialTerm e q}) ≤ _) hx
    rintro z (hz | ⟨q, hq, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hz)
    · exact Algebra.subset_adjoin (Or.inr (HomogeneousComponents.monomialTerm_mem_monoidTermAlgebra e y W hq))
  have hE' : IsEtaleInclusion (monoidTermAlgebra (vk := vk) e Q' y W) (Algebra.adjoin vk.integer ((B : Set K') ∪ {f | ∃ q ∈ Q', f = monomialTerm e q})) hP'A' := by
    refine HomogeneousComponents.isEtaleInclusion_of_le_of_eq_tmul P _ _ B _ hPP' hP'L hPL hPB hAA' hP'A' hgen ?_ hEB
    intro t
    letI : Algebra P B := (Subalgebra.inclusion hPB).toRingHom.toAlgebra
    obtain ⟨n, x, hx⟩ := tensor_normalForm_of_away P _ hPL s hsP hs0 hsL hsh (X := B) t
    exact ⟨_, x, pow_ne_zero n (inv_ne_zero hs0), hx⟩
  have hcl : ∀ (Q'' : Set (k × (Fin r → ℤ))) (_ : IsPolytopeMonoid vk Q'') (h : monoidTermAlgebra (vk := vk) e Q'' y W ≤ monoidTermAlgebra (vk := vk) e Set.univ y W),
      letI := (Subalgebra.inclusion h).toRingHom.toAlgebra
      ∀ w : monoidTermAlgebra (vk := vk) e Set.univ y W, IsIntegral (monoidTermAlgebra (vk := vk) e Q'' y W) w → (w : K') ∈ monoidTermAlgebra (vk := vk) e Q'' y W := by
    rintro Q'' ⟨m', t', -, rfl⟩ h
    exact HomogeneousComponents.monoidTermAlgebra_polytopeMonoid_isIntegrallyClosedIn e t' y W hLtop h
  have hnorm : ∀ x : K', IsIntegral (Algebra.adjoin vk.integer ((B : Set K') ∪ {f | ∃ q ∈ Q', f = monomialTerm e q})) x →
      x ∈ Algebra.adjoin vk.integer ((B : Set K') ∪ {f | ∃ q ∈ Q', f = monomialTerm e q}) := by
    refine HomogeneousComponents.mem_of_isIntegral_of_isEtaleInclusion hB _ _ B _ hP'L hP'A' hAA' hchB s (hPB hsP) hs0 haway hsL (hcl Q' hQ' hP'L) ?_ hE'
    intro t
    letI : Algebra (monoidTermAlgebra (vk := vk) e Q' y W) (Algebra.adjoin vk.integer ((B : Set K') ∪ {f | ∃ q ∈ Q', f = monomialTerm e q})) :=
      (Subalgebra.inclusion hP'A').toRingHom.toAlgebra
    obtain ⟨n, x, hx⟩ := HomogeneousComponents.exists_eq_tmul_right e y W hQ' _ le_rfl hP'L
      (X := Algebra.adjoin vk.integer ((B : Set K') ∪ {f | ∃ q ∈ Q', f = monomialTerm e q})) t
    exact ⟨x, _, HomogeneousComponents.uniformizerInvPow_ne_zero e y W n, hx⟩
  refine ⟨⟨hFG, ?_, hnorm⟩, hP'A', hE'⟩
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hchB.2.1 x
  exact ⟨a, hAA' ha, b, hAA' hb, hb0, rfl⟩

theorem monomialTerm_pow_div_var (i : K →ₐ[k] K') {r m : ℕ} (e : Fin r → Kˣ) (v : Fin m → K') (hv0 : ∀ b, v b ≠ 0)
    (a : k × (Fin r → ℤ)) (N : Fin m → ℕ) (b : Fin m) :
    monomialTerm (appendVarUnits i e v hv0) (a.1 ^ N b, inlExponents r m (N b • a.2) - inrExponents r m (Pi.single b 1)) = i (monomialTerm e a) ^ N b / v b := by
  classical
  rw [monomialTerm_appendVarUnits]
  have h1 : (fun j => (inlExponents r m (N b • a.2) - inrExponents r m (Pi.single b 1)) (Fin.castAdd m j)) = N b • a.2 := by
    funext j; simp
  have h2 : monomialTerm e (a.1 ^ N b, N b • a.2) = monomialTerm e a ^ N b := by
    simp only [monomialTerm_eq]
    rw [map_pow, laurentMonomial_nsmul, mul_pow]
  simp only [h1, h2]
  rw [map_pow, div_eq_mul_inv]
  congr 1
  rw [Finset.prod_eq_single b]
  · simp
  · intro c _ hc; simp [Pi.single_apply, hc]
  · simp

theorem exists_pow_mul_mem_adjoinVars (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv0 : ∀ b, v b ≠ 0) {r c d n : ℕ} (e : Fin r → Kˣ)
    (t : Fin n → Fin r → kˣ) (y : Fin c → K) (W : Fin d → K) {x : K'}
    (hx : x ∈ monoidTermAlgebra (vk := vk) (appendVarUnits i e v hv0) Set.univ (i ∘ y) (i ∘ W)) :
    ∃ j : ℕ, (algebraMap k K' (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) * ∏ b, v b) ^ j * x ∈ adjoinVars i (monoidTermAlgebra (vk := vk) e (polytopeMonoid vk t) y W) v := by
  have hmem : ∀ z ∈ monoidTermAlgebra (vk := vk) e (polytopeMonoid vk t) y W, i z ∈ adjoinVars i (monoidTermAlgebra (vk := vk) e (polytopeMonoid vk t) y W) v :=
    fun z hz => Algebra.subset_adjoin (Or.inl ⟨z, hz, rfl⟩)
  have hvm : ∀ b, v b ∈ adjoinVars i (monoidTermAlgebra (vk := vk) e (polytopeMonoid vk t) y W) v := fun b => Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)
  refine HomogeneousComponents.exists_pow_mul_mem_of_mem_adjoin _ _ (Subalgebra.mul_mem _ (HomogeneousComponents.algebraMap_uniformizer_mem _) (Subalgebra.prod_mem _ fun b _ => hvm b)) ?_ hx
  rintro u ((⟨q, -, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
  · obtain ⟨n₁, hn₁⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_uniformizer_pow_mul_mem_polytopeMonoid (vk := vk) t (q.1, fun j => q.2 (Fin.castAdd m j))
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ b, 0 ≤ (M : ℤ) + q.2 (Fin.natAdd r b) := by
      refine ⟨∑ b, (q.2 (Fin.natAdd r b)).natAbs, fun b => ?_⟩
      have h1 : (q.2 (Fin.natAdd r b)).natAbs ≤ ∑ b, (q.2 (Fin.natAdd r b)).natAbs :=
        Finset.single_le_sum (f := fun b => (q.2 (Fin.natAdd r b)).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      have h2 : ((q.2 (Fin.natAdd r b)).natAbs : ℤ) ≤ ((∑ b, (q.2 (Fin.natAdd r b)).natAbs : ℕ) : ℤ) := by exact_mod_cast h1
      have h3 : -((q.2 (Fin.natAdd r b)).natAbs : ℤ) ≤ q.2 (Fin.natAdd r b) := by rw [Int.natCast_natAbs]; exact neg_abs_le _
      linarith
    refine ⟨n₁ + M, ?_⟩
    have hzJ : ∀ b, 0 ≤ ((n₁ + M : ℕ) : ℤ) + q.2 (Fin.natAdd r b) := by
      intro b
      have := hM b
      push_cast
      linarith [Int.natCast_nonneg n₁]
    have hQ : (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ (n₁ + M) * q.1, fun j => q.2 (Fin.castAdd m j)) ∈ polytopeMonoid vk t := by
      have h' : (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ M * (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n₁ * q.1), fun j => q.2 (Fin.castAdd m j)) ∈ polytopeMonoid vk t :=
        Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.integral_mul_mem_polytopeMonoid hn₁ (by rw [map_pow]; exact pow_le_one' (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)).le M)
      have e : Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ M * (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n₁ * q.1) = Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ (n₁ + M) * q.1 := by
        rw [pow_add]; ring
      rwa [e] at h'
    have e1 : (algebraMap k K' (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) * ∏ b, v b) ^ (n₁ + M) * monomialTerm (appendVarUnits i e v hv0) q =
        i (monomialTerm e (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ (n₁ + M) * q.1, fun j => q.2 (Fin.castAdd m j))) *
          ∏ b, v b ^ (((n₁ + M : ℕ) : ℤ) + q.2 (Fin.natAdd r b)).toNat := by
      rw [monomialTerm_appendVarUnits, mul_pow, ← Finset.prod_pow]
      have h4 : i (monomialTerm e (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ (n₁ + M) * q.1, fun j => q.2 (Fin.castAdd m j))) =
          algebraMap k K' (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ (n₁ + M) * i (monomialTerm e (q.1, fun j => q.2 (Fin.castAdd m j))) := by
        simp only [monomialTerm_eq]
        rw [map_mul (algebraMap k K), map_pow, mul_assoc, map_mul i, map_pow, AlgHom.commutes]
      have h5 : ∀ b, v b ^ (((n₁ + M : ℕ) : ℤ) + q.2 (Fin.natAdd r b)).toNat = v b ^ (n₁ + M) * v b ^ q.2 (Fin.natAdd r b) := fun b => by
        rw [← zpow_natCast (v b) (((n₁ + M : ℕ) : ℤ) + q.2 (Fin.natAdd r b)).toNat, Int.toNat_of_nonneg (hzJ b), zpow_add₀ (hv0 b),
          zpow_natCast]
      rw [h4]
      simp only [h5]
      rw [Finset.prod_mul_distrib]
      ring
    rw [e1]
    exact Subalgebra.mul_mem _ (hmem _ (HomogeneousComponents.monomialTerm_mem_monoidTermAlgebra e y W hQ))
      (Subalgebra.prod_mem _ fun b _ => Subalgebra.pow_mem _ (hvm b) _)
  · exact ⟨0, by rw [pow_zero, one_mul]; exact hmem _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩)))⟩
  · exact ⟨0, by rw [pow_zero, one_mul]; exact hmem _ (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩))⟩

theorem cubeChart_eq_adjoin (i : K →ₐ[k] K') {A1 : Subalgebra vk.integer K} {r m n : ℕ} (e : Fin r → Kˣ) (v : Fin m → K') (hv0 : ∀ b, v b ≠ 0)
    (t : Fin n → Fin r → kˣ) {a : k × (Fin r → ℤ)} (ha : a ∈ polytopeMonoid vk t) (ha0 : a.1 ≠ 0) (N : Fin m → ℕ)
    (hQA1 : ∀ q ∈ polytopeMonoid vk t, monomialTerm e q ∈ A1) :
    cubeChart i A1 e v hv0 (polytopeMonoid vk t) a N =
      Algebra.adjoin vk.integer ((adjoinChartVars i A1 v : Set K') ∪ Set.range fun b => i (monomialTerm e a) ^ N b / v b) := by
  have hiB : ∀ z ∈ A1, i z ∈ adjoinChartVars i A1 v := fun z hz => Algebra.subset_adjoin (Or.inl ⟨z, hz, rfl⟩)
  have hvB : ∀ b, v b ∈ adjoinChartVars i A1 v := fun b => Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro z (hz | ⟨q, hq, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hz)
    · exact monomialTerm_mem_of_mem_cubeMonoid i e v hv0 ha0 N _
        (fun p hp => Algebra.subset_adjoin (Or.inl (hiB _ (hQA1 p hp))))
        (fun b => Algebra.subset_adjoin (Or.inl (hvB b)))
        (fun b => Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)) hq
  · apply Algebra.adjoin_le
    rintro z (hz | ⟨b, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hz)
    · exact Algebra.subset_adjoin (Or.inr ⟨_, pow_sub_single_mem_cubeMonoid t ha ha0 N b, (monomialTerm_pow_div_var i e v hv0 a N b).symm⟩)

theorem isLogChart_cubeChart_of_radical_eq (hB : SpecLocalizationProperties vk) (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv : AlgebraicIndependent i.fieldRange v)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (hv0 : ∀ b, v b ≠ 0) (N : Fin m → ℕ)
    {π₀ : IdealSheaf vk K} {A1 : Subalgebra vk.integer K} {r c d n : ℕ} {e : Fin r → Kˣ} {t : Fin n → Fin r → kˣ} (hn : 0 < n)
    {y : Fin c → K} {W : Fin d → K} {a₀ a : k × (Fin r → ℤ)} (h : IsLogChart π₀ A1 e (polytopeMonoid vk t) y W a₀)
    (ha : a ∈ polytopeMonoid vk t) (ha0 : a.1 ≠ 0) (π' : IdealSheaf vk K')
    (hrad : ∀ T ∈ spec (cubeChart i A1 e v hv0 (polytopeMonoid vk t) a N),
      radical T (π' T) = radical T {monomialTerm (appendVarUnits i e v hv0) (a₀.1, inlExponents r m a₀.2)}) :
    IsLogChart π' (cubeChart i A1 e v hv0 (polytopeMonoid vk t) a N) (appendVarUnits i e v hv0) (cubeMonoid (polytopeMonoid vk t) a N) (i ∘ y) (i ∘ W)
      (a₀.1, inlExponents r m a₀.2) := by
  classical
  obtain ⟨hch, -, ⟨hPA, hEt⟩, hind, ha₀, ha₀0, hord, -⟩ := h
  have hQ'o : IsPolytopeMonoid vk (cubeMonoid (polytopeMonoid vk t) a N) := isPolytopeMonoid_cubeMonoid hn t a ha0 N
  have hLI : LogMonomialsLinearIndependent (k := k) (appendVarUnits i e v hv0) (cubeMonoid (polytopeMonoid vk t) a N) (i ∘ y) (i ∘ W) := logMonomialsLinearIndependent_appendVarUnits i v hv hv0 e _ _ y W hind
  obtain ⟨hPB, hEB⟩ := isEtaleInclusion_adjoinVars i v hv hPA hEt
  have hQA1 : ∀ q ∈ polytopeMonoid vk t, monomialTerm e q ∈ A1 := fun q hq => hPA (HomogeneousComponents.monomialTerm_mem_monoidTermAlgebra e y W hq)
  have hiB : ∀ z ∈ A1, i z ∈ adjoinVars i A1 v := fun z hz => Algebra.subset_adjoin (Or.inl ⟨z, hz, rfl⟩)
  have hvB : ∀ b, v b ∈ adjoinVars i A1 v := fun b => Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)
  have hPP' : adjoinVars i (monoidTermAlgebra (vk := vk) e (polytopeMonoid vk t) y W) v ≤ monoidTermAlgebra (vk := vk) (appendVarUnits i e v hv0) (cubeMonoid (polytopeMonoid vk t) a N) (i ∘ y) (i ∘ W) := by
    rw [← monoidTermAlgebra_appendVarUnits_eq_adjoinVars i v hv0 e (polytopeMonoid vk t) Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid y W]
    exact HomogeneousComponents.monoidTermAlgebra_mono _ _ _ (prodNonnegExponents_subset_cubeMonoid t ha N)
  have hs0 : algebraMap k K' (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) * ∏ b, v b ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).2 (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk))) (Finset.prod_ne_zero_iff.2 fun b _ => hv0 b)
  have hsP : algebraMap k K' (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) * ∏ b, v b ∈ adjoinVars i (monoidTermAlgebra (vk := vk) e (polytopeMonoid vk t) y W) v :=
    Subalgebra.mul_mem _ (HomogeneousComponents.algebraMap_uniformizer_mem _) (Subalgebra.prod_mem _ fun b _ => Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  have hsL : (algebraMap k K' (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) * ∏ b, v b)⁻¹ ∈ monoidTermAlgebra (vk := vk) (appendVarUnits i e v hv0) Set.univ (i ∘ y) (i ∘ W) := by
    have e1 : (algebraMap k K' (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) * ∏ b, v b)⁻¹ =
        monomialTerm (appendVarUnits i e v hv0) ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹, inrExponents r m (fun _ => -1)) := by
      rw [monomialTerm_appendVarUnits]
      have h0 : (fun j => inrExponents r m (fun _ => (-1 : ℤ)) (Fin.castAdd m j)) = 0 := by funext j; simp
      simp only [h0, monomialTerm_eq, laurentMonomial_zero, mul_one, inrExponents_natAdd, zpow_neg_one, AlgHom.commutes, map_inv₀, Finset.prod_inv_distrib,
        mul_inv]
    rw [e1]
    exact HomogeneousComponents.monomialTerm_mem_monoidTermAlgebra _ _ _ (Set.mem_univ _)
  have haway : Algebra.adjoin vk.integer ((adjoinVars i A1 v : Set K') ∪ {f | ∃ q ∈ cubeMonoid (polytopeMonoid vk t) a N, f = monomialTerm (appendVarUnits i e v hv0) q}) ≤
      away (adjoinVars i A1 v) (algebraMap k K' (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) * ∏ b, v b) := by
    apply Algebra.adjoin_le
    rintro z (hz | ⟨q, hq, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hz)
    · refine monomialTerm_mem_of_mem_cubeMonoid i e v hv0 ha0 N _ (fun p hp => Algebra.subset_adjoin (Or.inl (hiB _ (hQA1 p hp))))
        (fun b => Algebra.subset_adjoin (Or.inl (hvB b))) (fun b => ?_) hq
      refine (hB.mem_away (hPB hsP) hs0).2 ⟨1, ?_⟩
      have e2 : (algebraMap k K' (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) * ∏ b, v b) ^ 1 * (i (monomialTerm e a) ^ N b / v b) =
          algebraMap k K' (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) * (∏ x ∈ Finset.univ.erase b, v x) * i (monomialTerm e a) ^ N b := by
        rw [pow_one, ← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ b), div_eq_mul_inv]
        calc algebraMap k K' (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) * (v b * ∏ x ∈ Finset.univ.erase b, v x) * (i (monomialTerm e a) ^ N b * (v b)⁻¹)
            = algebraMap k K' (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) * (∏ x ∈ Finset.univ.erase b, v x) * i (monomialTerm e a) ^ N b * (v b * (v b)⁻¹) := by ring
          _ = _ := by rw [mul_inv_cancel₀ (hv0 b), mul_one]
      rw [e2]
      exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (HomogeneousComponents.algebraMap_uniformizer_mem _) (Subalgebra.prod_mem _ fun x _ => hvB x))
        (Subalgebra.pow_mem _ (hiB _ (hQA1 a ha)) _)
  have hFG : (Algebra.adjoin vk.integer ((adjoinVars i A1 v : Set K') ∪ {f | ∃ q ∈ cubeMonoid (polytopeMonoid vk t) a N, f = monomialTerm (appendVarUnits i e v hv0) q})).FG := by
    have e3 := cubeChart_eq_adjoin i (A1 := A1) e v hv0 t ha ha0 N hQA1
    unfold cubeChart adjoinChartVars at e3
    unfold adjoinVars
    rw [e3, Algebra.adjoin_union, Algebra.adjoin_eq]
    exact (adjoinVars_fg i hch.1 v).sup (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
  obtain ⟨hchart, hP'A', hE'⟩ := isAffineChart_adjoin_monomialTerms_of_isEtaleInclusion hB (appendVarUnits i e v hv0) (i ∘ y) (i ∘ W) (cubeMonoid (polytopeMonoid vk t) a N) hQ'o hLI
    (adjoinVars i (monoidTermAlgebra (vk := vk) e (polytopeMonoid vk t) y W) v) (adjoinVars i A1 v) hPB hEB (isAffineChart_adjoinVars i hch v hv hgen) hPP'
    (fun j => hiB _ (hPA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩)))))
    (fun j => hiB _ (hPA (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩))))
    _ hsP hs0 hsL (fun l hl => exists_pow_mul_mem_adjoinVars i v hv0 e t y W hl) haway hFG
  exact ⟨hchart, hQ'o, ⟨hP'A', hE'⟩, hLI, inlExponents_mem_cubeMonoid a N ha₀, ha₀0, exists_pow_div_inlExponents_mem_cubeMonoid t a ha0 N hord, hrad⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
