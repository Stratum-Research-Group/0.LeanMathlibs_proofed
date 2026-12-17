import Desingularization.LogResolution.JacobianAlgebraization.AdicCompletionLifts
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness
universe u
namespace Desingularization.LogResolution.JacobianResolution.ParameterIdealCompletion

theorem intDerivation_map_one {P : Type u} [CommRing P] (d : IntDerivation P) : d.1 1 = 0 := by
  have := d.2 1 1
  simp only [mul_one, one_mul] at this
  exact left_eq_add.1 this

variable (p : ℕ) [Fact p.Prime]

theorem exists_ringHom_lift_quotient_of_isPBasis {P E : Type u} [CommRing P] [CommRing E] [CharP P p] {D : ℕ} {v : Fin D → P} (hv : IsPBasis p v)
    (φ : P →+* E) (N : Ideal E) (hN : IsAdicComplete N E) (χ : P →+* E ⧸ N) :
    ∃ ψ : P →+* E, ∀ f, Ideal.Quotient.mk N (ψ f) = χ f := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨φ, fun f => by
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (χ f)
      rw [← hy, Subsingleton.elim (φ f) y]⟩
  have : CharP E p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast φ p, CharP.cast_eq_zero, map_zero])
  choose w hw using fun i => Ideal.Quotient.mk_surjective (χ (v i))
  obtain ⟨ψ, ⟨h1, -⟩, -⟩ := PBasisComponents.pBasisLiftUniqueOfAdicComplete (p := p) P E v hv N hN χ w hw
  exact ⟨ψ, fun f => by rw [← h1]; rfl⟩

theorem exists_ringHom_perturb_by_intDerivation {P E : Type u} [CommRing P] [CommRing E] [CharP P p] {D : ℕ} {v : Fin D → P} (hv : IsPBasis p v)
    {π : E} (hπ : IsAdicComplete (Ideal.span {π}) E) (ψ : P →+* E) {l : ℕ} (Dr : Fin l → IntDerivation P) (a : ℕ) (ha : 0 < a)
    (y : Fin l → E) : ∃ ψ' : P →+* E, ∀ f, π ^ (2 * a) ∣ ψ' f - (ψ f + π ^ a * ∑ j, y j * ψ ((Dr j).1 f)) := by
  let N : Ideal E := Ideal.span {π ^ (2 * a)}
  let δ : P → E := fun f => ∑ j, y j * ψ ((Dr j).1 f)
  have hadd : ∀ f g, δ (f + g) = δ f + δ g := fun f g => by
    simp only [δ, map_add, mul_add, Finset.sum_add_distrib]
  have hmul : ∀ f g, δ (f * g) = ψ f * δ g + ψ g * δ f := fun f g => by
    simp only [δ, (Dr _).2, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
  let χ : P →+* E ⧸ N :=
    { toFun := fun f => Ideal.Quotient.mk N (ψ f + π ^ a * δ f)
      map_one' := by simp [δ, intDerivation_map_one]
      map_zero' := by simp [δ]
      map_add' := fun f g => by rw [← map_add, hadd, map_add ψ]; congr 1; ring
      map_mul' := fun f g => by
        rw [← map_mul, Ideal.Quotient.eq, hmul, map_mul ψ, Ideal.mem_span_singleton]
        exact ⟨-(δ f * δ g), by ring⟩ }
  obtain ⟨ψ', h⟩ := exists_ringHom_lift_quotient_of_isPBasis p hv ψ N (isAdicComplete_span_pow hπ (by omega)) χ
  refine ⟨ψ', fun f => ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  exact h f

theorem exists_ringHom_pow_succ_dvd_of_pow_dvd {P E : Type u} [CommRing P] [CommRing E] [CharP P p] {D : ℕ} {v : Fin D → P} (hv : IsPBasis p v)
    {π : E} (hπ : IsAdicComplete (Ideal.span {π}) E) {l : ℕ} (F : Fin l → P) (Dr : Fin l → IntDerivation P) (m n : ℕ) (hmn : 2 * m < n)
    (ψ : P →+* E) (hj : ψ (jacobianDet Dr F) ∣ π ^ m) (hF : ∀ i, π ^ n ∣ ψ (F i)) :
    ∃ ψ' : P →+* E, ψ' (jacobianDet Dr F) ∣ π ^ m ∧ (∀ i, π ^ (n + 1) ∣ ψ' (F i)) ∧ ∀ f, π ^ (n - m) ∣ ψ' f - ψ f := by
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
  obtain ⟨ψ', h⟩ := exists_ringHom_perturb_by_intDerivation p hv hπ ψ Dr a (by omega) y
  have hc : ∀ f, π ^ a ∣ ψ' f - ψ f := fun f => by
    have h1 := (pow_dvd_pow π (show a ≤ 2 * a by omega)).trans (h f)
    have := dvd_add h1 (dvd_mul_right (π ^ a) (∑ j, y j * ψ ((Dr j).1 f)))
    convert this using 1; ring
  refine ⟨ψ', ?_, fun i => ?_, fun f => by simpa using hc f⟩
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

theorem newtonApproximation : NewtonApproximation.{u} p := by
  intro P E _ _ _ D v hv π hπ φ l F Dr m n hmn hj hF
  let Q : ℕ → (P →+* E) → Prop := fun k ψ => ψ (jacobianDet Dr F) ∣ π ^ m ∧ ∀ i, π ^ (n + k) ∣ ψ (F i)
  have hs : ∀ k (ψ : {ψ // Q k ψ}), ∃ ψ' : {ψ // Q (k + 1) ψ}, ∀ f, π ^ (n + k - m) ∣ ψ'.1 f - ψ.1 f := by
    intro k ψ
    obtain ⟨ψ', h1, h2, h3⟩ := exists_ringHom_pow_succ_dvd_of_pow_dvd p hv hπ F Dr m (n + k) (by omega) ψ.1 ψ.2.1 ψ.2.2
    exact ⟨⟨ψ', h1, h2⟩, h3⟩
  choose nx hnx using hs
  let s : (k : ℕ) → {ψ // Q k ψ} := fun k => Nat.rec ⟨φ, hj, hF⟩ nx k
  have hs1 : ∀ k f, π ^ (n + k - m) ∣ (s (k + 1)).1 f - (s k).1 f := fun k f => hnx k (s k) f
  obtain ⟨Ψ, hΨ⟩ := exists_ringHom_limit_of_pow_dvd_sub hπ (fun k => (s k).1) fun k f => (pow_dvd_pow π (by omega)).trans (hs1 k f)
  have h0 : ∀ k f, π ^ (n - m) ∣ (s k).1 f - φ f := by
    intro k f
    induction k with
    | zero => simp [s]
    | succ k ih => simpa using dvd_add ((pow_dvd_pow π (by omega : n - m ≤ n + k - m)).trans (hs1 k f)) ih
  refine ⟨Ψ, fun i => eq_zero_of_forall_pow_dvd hπ fun k => ?_, fun f => ?_⟩
  · simpa using dvd_add (hΨ k (F i)) ((pow_dvd_pow π (by omega : k ≤ n + k)).trans ((s k).2.2 i))
  · simpa using dvd_add (hΨ (n - m) f) (h0 (n - m) f)

end Desingularization.LogResolution.JacobianResolution.ParameterIdealCompletion
