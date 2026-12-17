import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.AdicLimits
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.ResolutionCharZero
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.PartialDerivativesOverPowerSeries
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionSetting
open MvPolynomial
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation

section
variable {P E : Type u} [CommRing P] [CommRing E]

def AdmitsFirstOrderMoves (π : E) (S : (P →+* E) → Prop) {l : ℕ} (Dr : Fin l → IntDerivation P) : Prop :=
  ∀ ψ, S ψ → ∀ a, 0 < a → ∀ y : Fin l → E,
    ∃ ψ', S ψ' ∧ ∀ f, π ^ (2 * a) ∣ ψ' f - (ψ f + π ^ a * ∑ j, y j * ψ ((Dr j).1 f))

def IsClosedUnderAdicLimits (π : E) (S : (P →+* E) → Prop) : Prop :=
  ∀ (Ψ : P →+* E) (s : ℕ → P →+* E), (∀ k, S (s k)) → (∀ k f, π ^ k ∣ Ψ f - s k f) → S Ψ

theorem exists_better_approx_of_jacobianDet_dvd {π : E} (hπ : IsAdicComplete (Ideal.span {π}) E) {S : (P →+* E) → Prop} {l : ℕ} (F : Fin l → P)
    (Dr : Fin l → IntDerivation P) (hmv : AdmitsFirstOrderMoves π S Dr) (m n : ℕ) (hmn : 2 * m < n)
    (ψ : P →+* E) (hS : S ψ) (hj : ψ (jacobianDet Dr F) ∣ π ^ m) (hF : ∀ i, π ^ n ∣ ψ (F i)) :
    ∃ ψ' : P →+* E, S ψ' ∧ ψ' (jacobianDet Dr F) ∣ π ^ m ∧ (∀ i, π ^ (n + 1) ∣ ψ' (F i)) ∧ ∀ f, π ^ (n - m) ∣ ψ' f - ψ f := by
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
  obtain ⟨ψ', hS', h⟩ := hmv ψ hS a (by omega) y
  have hc : ∀ f, π ^ a ∣ ψ' f - ψ f := fun f => by
    have h1 := (pow_dvd_pow π (show a ≤ 2 * a by omega)).trans (h f)
    have := dvd_add h1 (dvd_mul_right (π ^ a) (∑ j, y j * ψ ((Dr j).1 f)))
    convert this using 1; ring
  refine ⟨ψ', hS', ?_, fun i => ?_, fun f => by simpa using hc f⟩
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

theorem exists_common_zero_of_jacobianDet_dvd {π : E} (hπ : IsAdicComplete (Ideal.span {π}) E) {S : (P →+* E) → Prop} {l : ℕ} (F : Fin l → P)
    (Dr : Fin l → IntDerivation P) (hmv : AdmitsFirstOrderMoves π S Dr) (hlim : IsClosedUnderAdicLimits π S) (φ : P →+* E) (hφ : S φ) (m n : ℕ)
    (hmn : 2 * m < n) (hj : φ (jacobianDet Dr F) ∣ π ^ m) (hF : ∀ i, π ^ n ∣ φ (F i)) :
    ∃ ψ : P →+* E, S ψ ∧ (∀ i, ψ (F i) = 0) ∧ ∀ f, π ^ (n - m) ∣ ψ f - φ f := by
  let Q : ℕ → (P →+* E) → Prop := fun k ψ => S ψ ∧ ψ (jacobianDet Dr F) ∣ π ^ m ∧ ∀ i, π ^ (n + k) ∣ ψ (F i)
  have hs : ∀ k (ψ : {ψ // Q k ψ}), ∃ ψ' : {ψ // Q (k + 1) ψ}, ∀ f, π ^ (n + k - m) ∣ ψ'.1 f - ψ.1 f := by
    intro k ψ
    obtain ⟨ψ', h0, h1, h2, h3⟩ := exists_better_approx_of_jacobianDet_dvd hπ F Dr hmv m (n + k) (by omega) ψ.1 ψ.2.1 ψ.2.2.1 ψ.2.2.2
    exact ⟨⟨ψ', h0, h1, h2⟩, h3⟩
  choose nx hnx using hs
  let s : (k : ℕ) → {ψ // Q k ψ} := fun k => Nat.rec ⟨φ, hφ, hj, hF⟩ nx k
  have hs1 : ∀ k f, π ^ (n + k - m) ∣ (s (k + 1)).1 f - (s k).1 f := fun k f => hnx k (s k) f
  obtain ⟨Ψ, hΨ⟩ := exists_limit_ringHom hπ (fun k => (s k).1) fun k f => (pow_dvd_pow π (by omega)).trans (hs1 k f)
  have h0 : ∀ k f, π ^ (n - m) ∣ (s k).1 f - φ f := by
    intro k f
    induction k with
    | zero => simp [s]
    | succ k ih => simpa using dvd_add ((pow_dvd_pow π (by omega : n - m ≤ n + k - m)).trans (hs1 k f)) ih
  refine ⟨Ψ, hlim Ψ (fun k => (s k).1) (fun k => (s k).2.1) hΨ, fun i => eq_zero_of_forall_pow_dvd hπ fun k => ?_, fun f => ?_⟩
  · simpa using dvd_add (hΨ k (F i)) ((pow_dvd_pow π (by omega : k ≤ n + k)).trans ((s k).2.2.2 i))
  · simpa using dvd_add (hΨ (n - m) f) (h0 (n - m) f)

noncomputable def firstOrderPerturbation (π : E) (ψ : P →+* E) {l : ℕ} (Dr : Fin l → IntDerivation P) (a : ℕ) (y : Fin l → E) :
    P →+* E ⧸ Ideal.span {π ^ (2 * a)} :=
  let δ : P → E := fun f => ∑ j, y j * ψ ((Dr j).1 f)
  have hadd : ∀ f g, δ (f + g) = δ f + δ g := fun f g => by
    simp only [δ, map_add, mul_add, Finset.sum_add_distrib]
  have hmul : ∀ f g, δ (f * g) = ψ f * δ g + ψ g * δ f := fun f g => by
    simp only [δ, (Dr _).2, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
  { toFun := fun f => Ideal.Quotient.mk _ (ψ f + π ^ a * δ f)
    map_one' := by simp [δ, IntDerivation.map_one]
    map_zero' := by simp [δ]
    map_add' := fun f g => by rw [← map_add, hadd, map_add ψ]; congr 1; ring
    map_mul' := fun f g => by
      rw [← map_mul, Ideal.Quotient.eq, hmul, map_mul ψ, Ideal.mem_span_singleton]
      exact ⟨-(δ f * δ g), by ring⟩ }

theorem firstOrderPerturbation_apply (π : E) (ψ : P →+* E) {l : ℕ} (Dr : Fin l → IntDerivation P) (a : ℕ) (y : Fin l → E) (f : P) :
    firstOrderPerturbation π ψ Dr a y f = Ideal.Quotient.mk _ (ψ f + π ^ a * ∑ j, y j * ψ ((Dr j).1 f)) := rfl

end

section
variable {κ : Type u} [Field κ] {m N : ℕ} {E : Type u} [CommRing E]

theorem algebraMap_mvPolynomialOverPolynomial (c : κ) : algebraMap κ (MvPolynomialOverPolynomial κ m N) c = C (C c) := rfl

noncomputable def varOverPolynomial (κ : Type u) [Field κ] (m N : ℕ) : Fin m ⊕ Fin N → MvPolynomialOverPolynomial κ m N
  | Sum.inl i => C (X i)
  | Sum.inr j => X j

noncomputable def substPolynomial (φ : MvPolynomialOverPolynomial κ m N →+* E) (v : Fin m ⊕ Fin N → E) : MvPolynomialOverPolynomial κ m N →+* E :=
  eval₂Hom (eval₂Hom (φ.comp (algebraMap κ (MvPolynomialOverPolynomial κ m N))) fun i => v (Sum.inl i)) fun j => v (Sum.inr j)

theorem substPolynomial_algebraMap (φ : MvPolynomialOverPolynomial κ m N →+* E) (v : Fin m ⊕ Fin N → E) (c : κ) :
    substPolynomial φ v (algebraMap κ _ c) = φ (algebraMap κ _ c) := by
  simp only [substPolynomial, algebraMap_mvPolynomialOverPolynomial, eval₂Hom_C, RingHom.comp_apply]

theorem substPolynomial_var (φ : MvPolynomialOverPolynomial κ m N →+* E) (v : Fin m ⊕ Fin N → E) (k : Fin m ⊕ Fin N) : substPolynomial φ v (varOverPolynomial κ m N k) = v k := by
  cases k <;> simp [substPolynomial, varOverPolynomial]

theorem ringHom_ext_mvPolynomialOverPolynomial {Q : Type u} [CommRing Q] (f g : MvPolynomialOverPolynomial κ m N →+* Q) (h1 : ∀ c : κ, f (algebraMap κ _ c) = g (algebraMap κ _ c))
    (h2 : ∀ k, f (varOverPolynomial κ m N k) = g (varOverPolynomial κ m N k)) : f = g := by
  have hC : f.comp C = g.comp C :=
    MvPolynomial.ringHom_ext (fun c => by simpa [algebraMap_mvPolynomialOverPolynomial] using h1 c) (fun i => by simpa [varOverPolynomial] using h2 (Sum.inl i))
  exact MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun hC r) fun j => by simpa [varOverPolynomial] using h2 (Sum.inr j)

theorem pow_two_mul_dvd_substPolynomial_sub (π : E) (ψ : MvPolynomialOverPolynomial κ m N →+* E) {l : ℕ} (Dr : Fin l → IntDerivation (MvPolynomialOverPolynomial κ m N))
    (hc : ∀ j (c : κ), (Dr j).1 (algebraMap κ _ c) = 0) (a : ℕ) (y : Fin l → E) (f : MvPolynomialOverPolynomial κ m N) :
    π ^ (2 * a) ∣ substPolynomial ψ (fun k => ψ (varOverPolynomial κ m N k) + π ^ a * ∑ j, y j * ψ ((Dr j).1 (varOverPolynomial κ m N k))) f -
      (ψ f + π ^ a * ∑ j, y j * ψ ((Dr j).1 f)) := by
  have e : (Ideal.Quotient.mk (Ideal.span {π ^ (2 * a)})).comp
      (substPolynomial ψ (fun k => ψ (varOverPolynomial κ m N k) + π ^ a * ∑ j, y j * ψ ((Dr j).1 (varOverPolynomial κ m N k)))) = firstOrderPerturbation π ψ Dr a y := by
    refine ringHom_ext_mvPolynomialOverPolynomial _ _ (fun c => ?_) fun k => ?_
    · rw [RingHom.comp_apply, substPolynomial_algebraMap, firstOrderPerturbation_apply]
      simp only [hc, map_zero, mul_zero, Finset.sum_const_zero, add_zero]
    · rw [RingHom.comp_apply, substPolynomial_var, firstOrderPerturbation_apply]
  have := RingHom.congr_fun e f
  rw [RingHom.comp_apply, firstOrderPerturbation_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton] at this
  exact this

theorem pderivOverPolynomial_algebraMap (k : Fin m ⊕ Fin N) (c : κ) : (pderivOverPolynomial κ m N k).1 (algebraMap κ _ c) = 0 := by
  rw [algebraMap_mvPolynomialOverPolynomial]
  cases k with
  | inl i => rw [pderivOverPolynomial, extendDerMvPolynomial_C]; simp [derOfDerivation]
  | inr j => rw [pderivOverPolynomial, extendDerMvPolynomial_C]; simp [zeroDer]

def AgreesOnField (φ : MvPolynomialOverPolynomial κ m N →+* E) (ψ : MvPolynomialOverPolynomial κ m N →+* E) : Prop := ∀ c : κ, ψ (algebraMap κ _ c) = φ (algebraMap κ _ c)

theorem admitsFirstOrderMoves_agreesOnField (π : E) (φ : MvPolynomialOverPolynomial κ m N →+* E) {l : ℕ} (Dr : Fin l → IntDerivation (MvPolynomialOverPolynomial κ m N))
    (hc : ∀ j (c : κ), (Dr j).1 (algebraMap κ _ c) = 0) : AdmitsFirstOrderMoves π (AgreesOnField φ) Dr := by
  intro ψ hψ a _ y
  exact ⟨_, fun c => (substPolynomial_algebraMap _ _ c).trans (hψ c), pow_two_mul_dvd_substPolynomial_sub π ψ Dr hc a y⟩

theorem isClosedUnderAdicLimits_agreesOnField {π : E} (hπ : IsAdicComplete (Ideal.span {π}) E) (φ : MvPolynomialOverPolynomial κ m N →+* E) : IsClosedUnderAdicLimits π (AgreesOnField φ) := by
  intro Ψ s hs h c
  exact sub_eq_zero.1 (eq_zero_of_forall_pow_dvd hπ fun k => by have := h k (algebraMap κ _ c); rwa [hs k c] at this)

theorem newtonLemmaOverPolynomial : NewtonLemmaOverPolynomial.{u} := by
  intro κ _ m N E _ π hπ φ l F s a n han hj hF
  obtain ⟨ψ, hS, h0, h1⟩ := exists_common_zero_of_jacobianDet_dvd hπ F (pderivOverPolynomial κ m N ∘ s) (admitsFirstOrderMoves_agreesOnField π φ _ fun j c => pderivOverPolynomial_algebraMap (s j) c) (isClosedUnderAdicLimits_agreesOnField hπ φ) φ
    (fun _ => rfl) a n han hj hF
  exact ⟨ψ, h0, hS, h1⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation
