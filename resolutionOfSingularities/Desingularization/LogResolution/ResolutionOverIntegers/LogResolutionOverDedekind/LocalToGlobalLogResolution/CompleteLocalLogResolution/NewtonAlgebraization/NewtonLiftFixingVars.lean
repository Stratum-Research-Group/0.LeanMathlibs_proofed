import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SncIdealFamilyDefs
import Desingularization.LogResolution.JacobianAlgebraization.NewtonApproximation
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.ParameterIdealCompletion

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace NewtonApproximation

variable (p : ℕ) [Fact p.Prime]

theorem exists_ringHom_approx_add_derivations_fixing_vars {R₀ E : Type u} [CommRing R₀] [CommRing E] {N : ℕ} [CharP (MvPolynomial (Fin N) R₀) p] {D : ℕ}
    {v : Fin D → MvPolynomial (Fin N) R₀} (hv : IsPBasis p v) {π : E} (hπ : IsAdicComplete (Ideal.span {π}) E)
    (ψ : MvPolynomial (Fin N) R₀ →+* E) {l : ℕ} (Dr : Fin l → IntDerivation (MvPolynomial (Fin N) R₀)) (a : ℕ) (ha : 0 < a)
    (y : Fin l → E) (S : Set (Fin N)) (hS : ∀ j, ∀ k ∈ S, (Dr j).1 (MvPolynomial.X k) = 0) :
    ∃ ψ' : MvPolynomial (Fin N) R₀ →+* E, (∀ f, π ^ (2 * a) ∣ ψ' f - (ψ f + π ^ a * ∑ j, y j * ψ ((Dr j).1 f))) ∧
      ∀ k ∈ S, ψ' (MvPolynomial.X k) = ψ (MvPolynomial.X k) := by
  classical
  obtain ⟨ψ', h⟩ := exists_ringHom_perturb_by_intDerivation p hv hπ ψ Dr a ha y
  let ψ'' : MvPolynomial (Fin N) R₀ →+* E := MvPolynomial.eval₂Hom (ψ'.comp MvPolynomial.C)
    (fun k => if k ∈ S then ψ (MvPolynomial.X k) else ψ' (MvPolynomial.X k))
  have hX : ∀ k ∈ S, π ^ (2 * a) ∣ ψ' (MvPolynomial.X k) - ψ (MvPolynomial.X k) := fun k hk => by
    have := h (MvPolynomial.X k)
    simpa [hS _ k hk] using this
  have hag : (Ideal.Quotient.mk (Ideal.span {π ^ (2 * a)})).comp ψ'' =
      (Ideal.Quotient.mk (Ideal.span {π ^ (2 * a)})).comp ψ' := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [ψ'']
    · intro k
      simp only [RingHom.comp_apply, ψ'', MvPolynomial.eval₂Hom_X']
      split_ifs with hk
      · rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact (dvd_sub_comm).1 (hX k hk)
      · rfl
  have hd : ∀ f, π ^ (2 * a) ∣ ψ'' f - ψ' f := fun f => by
    have := congrArg (fun g => g f) hag
    simp only [RingHom.comp_apply] at this
    rwa [Ideal.Quotient.eq, Ideal.mem_span_singleton] at this
  refine ⟨ψ'', fun f => ?_, fun k hk => ?_⟩
  · have := dvd_add (hd f) (h f)
    convert this using 1; ring
  · simp [ψ'', hk]

theorem exists_ringHom_pow_succ_dvd_fixing_vars {R₀ E : Type u} [CommRing R₀] [CommRing E] {N : ℕ} [CharP (MvPolynomial (Fin N) R₀) p] {D : ℕ}
    {v : Fin D → MvPolynomial (Fin N) R₀} (hv : IsPBasis p v) {π : E} (hπ : IsAdicComplete (Ideal.span {π}) E) {l : ℕ}
    (F : Fin l → MvPolynomial (Fin N) R₀) (Dr : Fin l → IntDerivation (MvPolynomial (Fin N) R₀)) (S : Set (Fin N))
    (hS : ∀ j, ∀ k ∈ S, (Dr j).1 (MvPolynomial.X k) = 0) (m n : ℕ) (hmn : 2 * m < n)
    (ψ : MvPolynomial (Fin N) R₀ →+* E) (hj : ψ (jacobianDet Dr F) ∣ π ^ m) (hF : ∀ i, π ^ n ∣ ψ (F i)) :
    ∃ ψ' : MvPolynomial (Fin N) R₀ →+* E, ψ' (jacobianDet Dr F) ∣ π ^ m ∧ (∀ i, π ^ (n + 1) ∣ ψ' (F i)) ∧
      (∀ f, π ^ (n - m) ∣ ψ' f - ψ f) ∧ ∀ k ∈ S, ψ' (MvPolynomial.X k) = ψ (MvPolynomial.X k) := by
  obtain ⟨w, hw⟩ := hj
  choose g hg using hF
  let M : Matrix (Fin l) (Fin l) E := Matrix.of fun i j => ψ ((Dr j).1 (F i))
  have hM : M.det = ψ (jacobianDet Dr F) := by
    rw [jacobianDet, RingHom.map_det]; rfl
  let y : Fin l → E := (-w) • (M.adjugate.mulVec g)
  have hy : ∀ i, ∑ j, y j * ψ ((Dr j).1 (F i)) = -(π ^ m * g i) := fun i => by
    have : M.mulVec y = (-w * M.det) • g := by
      simp only [y, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
        smul_smul]
    have h2 := congrFun this i
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at h2
    rw [Finset.sum_congr rfl fun j _ => mul_comm (y j) _, h2, hw, ← hM]
    simp only [M]; ring
  obtain ⟨a, rfl⟩ : ∃ a, n = m + a := ⟨n - m, by omega⟩
  obtain ⟨ψ', h, hSX⟩ := exists_ringHom_approx_add_derivations_fixing_vars p hv hπ ψ Dr a (by omega) y S hS
  have hc : ∀ f, π ^ a ∣ ψ' f - ψ f := fun f => by
    have h1 := (pow_dvd_pow π (show a ≤ 2 * a by omega)).trans (h f)
    have := dvd_add h1 (dvd_mul_right (π ^ a) (∑ j, y j * ψ ((Dr j).1 f)))
    convert this using 1; ring
  refine ⟨ψ', ?_, fun i => ?_, fun f => by simpa using hc f, hSX⟩
  · obtain ⟨c, hc'⟩ := hc (jacobianDet Dr F)
    obtain ⟨b, rfl⟩ : ∃ b, a = m + 1 + b := ⟨a - m - 1, by omega⟩
    obtain ⟨u, hu⟩ := isUnit_one_add_mul hπ (π ^ b * c * w)
    refine ⟨w * ↑u⁻¹, ?_⟩
    have e : ψ' (jacobianDet Dr F) * w = π ^ m * u := by
      rw [hu, sub_eq_iff_eq_add.1 hc', add_mul, ← hw]; ring
    rw [← mul_assoc, e, mul_assoc, Units.mul_inv, mul_one]
  · have h1 := h (F i)
    rw [hy, hg i] at h1
    have e : π ^ (m + a) * g i + π ^ a * -(π ^ m * g i) = 0 := by ring
    rw [e, sub_zero] at h1
    exact (pow_dvd_pow π (by omega)).trans h1

end NewtonApproximation

variable (p : ℕ) [Fact p.Prime]

theorem existsNewtonLiftFixingVars : ExistsNewtonLiftFixingVars.{u} p := by
  intro R₀ E _ _ N _ D v hv π hπ φ l F Dr m n hmn hj hF S hS
  let Q : ℕ → (MvPolynomial (Fin N) R₀ →+* E) → Prop := fun k ψ => ψ (jacobianDet Dr F) ∣ π ^ m ∧
    (∀ i, π ^ (n + k) ∣ ψ (F i)) ∧ ∀ k' ∈ S, ψ (MvPolynomial.X k') = φ (MvPolynomial.X k')
  have hs : ∀ k (ψ : {ψ // Q k ψ}), ∃ ψ' : {ψ // Q (k + 1) ψ}, ∀ f, π ^ (n + k - m) ∣ ψ'.1 f - ψ.1 f := by
    intro k ψ
    obtain ⟨ψ', h1, h2, h3, h4⟩ := NewtonApproximation.exists_ringHom_pow_succ_dvd_fixing_vars p hv hπ F Dr S hS m (n + k) (by omega) ψ.1 ψ.2.1 ψ.2.2.1
    exact ⟨⟨ψ', h1, h2, fun k' hk' => (h4 k' hk').trans (ψ.2.2.2 k' hk')⟩, h3⟩
  choose nx hnx using hs
  let s : (k : ℕ) → {ψ // Q k ψ} := fun k => Nat.rec ⟨φ, hj, hF, fun _ _ => rfl⟩ nx k
  have hs1 : ∀ k f, π ^ (n + k - m) ∣ (s (k + 1)).1 f - (s k).1 f := fun k f => hnx k (s k) f
  obtain ⟨Ψ, hΨ⟩ := exists_ringHom_limit_of_pow_dvd_sub hπ (fun k => (s k).1) fun k f => (pow_dvd_pow π (by omega)).trans (hs1 k f)
  have h0 : ∀ k f, π ^ (n - m) ∣ (s k).1 f - φ f := by
    intro k f
    induction k with
    | zero => simp [s]
    | succ k ih => simpa using dvd_add ((pow_dvd_pow π (by omega : n - m ≤ n + k - m)).trans (hs1 k f)) ih
  refine ⟨Ψ, fun i => eq_zero_of_forall_pow_dvd hπ fun k => ?_, fun f => ?_, fun k hk => ?_⟩
  · simpa using dvd_add (hΨ k (F i)) ((pow_dvd_pow π (by omega : k ≤ n + k)).trans ((s k).2.2.1 i))
  · simpa using dvd_add (hΨ (n - m) f) (h0 (n - m) f)
  · refine sub_eq_zero.1 (eq_zero_of_forall_pow_dvd hπ fun j => ?_)
    have := hΨ j (MvPolynomial.X k)
    rwa [(s j).2.2.2 k hk] at this

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
