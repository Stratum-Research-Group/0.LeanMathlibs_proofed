import Mathlib
import Foliation.Curves.Local.ThickTowers.DerivationsOnAlgebraicExtensions

namespace Foliation.Curves.Local.ThickTowers

open Finset

variable {k Ω ι : Type*} [Field k] [Field Ω] [Algebra k Ω]

def monomialMulSet (xp : ℝ → Ω) (R : Subring Ω) (N : ℝ) : Set Ω := {z | ∃ r ∈ R, z = xp N * r}

section Mono
variable (Λ : AddSubgroup ℝ) (xp : ℝ → Ω)

theorem monomial_neg_mul_self (hx0 : xp 0 = 1) (hxm : ∀ a ∈ Λ, ∀ b ∈ Λ, xp (a + b) = xp a * xp b)
    {a : ℝ} (ha : a ∈ Λ) : xp (-a) * xp a = 1 := by
  rw [← hxm _ (neg_mem ha) _ ha, neg_add_cancel, hx0]

theorem neg_mem_monomialMulSet {R : Subring Ω} {N : ℝ} {z : Ω} (hz : z ∈ monomialMulSet xp R N) : -z ∈ monomialMulSet xp R N := by
  obtain ⟨r, hr, rfl⟩ := hz
  exact ⟨-r, neg_mem hr, by ring⟩

theorem monomialMulSet_mono {R R' : Subring Ω} (h : R ≤ R') {N : ℝ} {z : Ω} (hz : z ∈ monomialMulSet xp R N) :
    z ∈ monomialMulSet xp R' N := by
  obtain ⟨r, hr, rfl⟩ := hz
  exact ⟨r, h hr, rfl⟩

theorem monomial_mul_mem_monomialMulSet (hxm : ∀ a ∈ Λ, ∀ b ∈ Λ, xp (a + b) = xp a * xp b) {R : Subring Ω}
    {M N : ℝ} (hM : M ∈ Λ) (hN : N ∈ Λ) {z : Ω} (hz : z ∈ monomialMulSet xp R N) : xp M * z ∈ monomialMulSet xp R (M + N) := by
  obtain ⟨r, hr, rfl⟩ := hz
  exact ⟨r, hr, by rw [hxm _ hM _ hN]; ring⟩

theorem mul_mem_monomialMulSet (hxm : ∀ a ∈ Λ, ∀ b ∈ Λ, xp (a + b) = xp a * xp b) {R : Subring Ω}
    {M N : ℝ} (hM : M ∈ Λ) (hN : N ∈ Λ) {z w : Ω} (hz : z ∈ monomialMulSet xp R M) (hw : w ∈ monomialMulSet xp R N) :
    z * w ∈ monomialMulSet xp R (M + N) := by
  obtain ⟨r, hr, rfl⟩ := hz
  obtain ⟨s, hs, rfl⟩ := hw
  exact ⟨r * s, mul_mem hr hs, by rw [hxm _ hM _ hN]; ring⟩

theorem derivation_monomial_neg (D : Derivation k Ω Ω) (hx0 : xp 0 = 1)
    (hxm : ∀ a ∈ Λ, ∀ b ∈ Λ, xp (a + b) = xp a * xp b) {ρ : ℝ} (hρ : ρ ∈ Λ) {κ : Ω}
    (hκ : D (xp ρ) = κ * xp ρ) : D (xp (-ρ)) = -κ * xp (-ρ) := by
  have h1 := monomial_neg_mul_self Λ xp hx0 hxm hρ
  have h2 := congrArg D h1
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul, hκ] at h2
  linear_combination xp (-ρ) * h2 - (κ * xp (-ρ) + D (xp (-ρ))) * h1

end Mono

theorem rescaledDeriv_mem_monomialMulSet (Λ : AddSubgroup ℝ) (xp : ℝ → Ω)
    (hxm : ∀ a ∈ Λ, ∀ b ∈ Λ, xp (a + b) = xp a * xp b) (Rj1 : Subring Ω)
    (dys du0 θ : Ω → Ω) (ρ0 σ N' : ℝ) (hρ0 : ρ0 ∈ Λ) (hσ : σ ∈ Λ) (hN' : N' ∈ Λ)
    (hdy : ∀ z, dys z = xp (-ρ0) * du0 z)
    (hdu : ∀ z, du0 z = xp (-σ) * θ z)
    (hmon : ∀ N ∈ Λ, ∀ z ∈ monomialMulSet xp Rj1 N, θ z ∈ monomialMulSet xp Rj1 N)
    (ap : Ω) (hap : ap ∈ monomialMulSet xp Rj1 N') :
    dys ap ∈ monomialMulSet xp Rj1 (N' - ρ0 - σ) := by
  have h1 := hmon N' hN' ap hap
  have h2 := monomial_mul_mem_monomialMulSet Λ xp hxm (neg_mem hσ) hN' h1
  have h3 := monomial_mul_mem_monomialMulSet Λ xp hxm (neg_mem hρ0) (add_mem (neg_mem hσ) hN') h2
  rw [hdy, hdu]
  have e : N' - ρ0 - σ = -ρ0 + (-σ + N') := by ring
  rw [e]; exact h3

theorem derivation_rescaledCoord_eq (Λ : AddSubgroup ℝ) (xp : ℝ → Ω) (hx0 : xp 0 = 1)
    (hxm : ∀ a ∈ Λ, ∀ b ∈ Λ, xp (a + b) = xp a * xp b) (D : Derivation k Ω Ω)
    (S : Finset ι) (y0 a nxt r pa κ u : Ω) (ρ : ℝ) (y0s nxt0s rs lam : ι → Ω)
    (hρ : ρ ∈ Λ)
    (hu : u = xp (-ρ) * (y0 - a))
    (hκ : D (xp ρ) = κ * xp ρ)
    (hr : r = D y0 - nxt)
    (hrs : ∀ s ∈ S, rs s = D (y0s s) - nxt0s s)
    (hDa : D a = pa + ∑ s ∈ S, lam s * D (y0s s)) :
    D u = xp (-ρ) * nxt + xp (-ρ) * (r - ∑ s ∈ S, lam s * rs s) - κ * u
      - xp (-ρ) * (pa + ∑ s ∈ S, lam s * nxt0s s) := by
  have hn := derivation_monomial_neg Λ xp D hx0 hxm hρ hκ
  have hsum : ∑ s ∈ S, lam s * D (y0s s) = ∑ s ∈ S, lam s * rs s + ∑ s ∈ S, lam s * nxt0s s := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    rw [hrs s hs]; ring
  have hDu : D u = xp (-ρ) * (D y0 - D a) + (y0 - a) * D (xp (-ρ)) := by
    rw [hu, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sub]
  rw [hDu, hn, hDa, hsum, hu, hr]
  ring

theorem derivation_finsetSum_apply [DecidableEq ι] (T : Finset ι) (f : ι → Derivation k Ω Ω) (z : Ω) :
    (∑ s ∈ T, f s) z = ∑ s ∈ T, f s z := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert s T hs ih => rw [sum_insert hs, sum_insert hs, Derivation.add_apply, ih]

theorem derivation_eq_add_sum_of_isAlgebraic_adjoin [CharZero Ω] [DecidableEq ι] (D par0 : Derivation k Ω Ω) (dy : ι → Derivation k Ω Ω) (S : Finset ι)
    (y0s : ι → Ω) (L Lj1 : IntermediateField k Ω)
    (hL : ∀ a ∈ L, D a = par0 a) (hdyL : ∀ s ∈ S, ∀ a ∈ L, dy s a = 0)
    (hpar : ∀ s ∈ S, par0 (y0s s) = 0)
    (hdual : ∀ s ∈ S, ∀ s' ∈ S, dy s (y0s s') = if s = s' then 1 else 0)
    (halg : ∀ z ∈ Lj1, IsAlgebraic (IntermediateField.adjoin L (y0s '' (S : Set ι))) z) :
    ∀ a ∈ Lj1, D a = par0 a + ∑ s ∈ S, dy s a * D (y0s s) := by
  let θ₂ : Derivation k Ω Ω := par0 + ∑ s ∈ S, D (y0s s) • dy s
  have hθ : ∀ z, θ₂ z = par0 z + ∑ s ∈ S, dy s z * D (y0s s) := by
    intro z
    have e : (∑ s ∈ S, D (y0s s) • dy s) z = ∑ s ∈ S, (D (y0s s) • dy s) z :=
      derivation_finsetSum_apply S _ z
    simp only [θ₂, Derivation.coe_add, Pi.add_apply, e, Derivation.smul_apply, smul_eq_mul]
    congr 1
    exact sum_congr rfl fun s _ => mul_comm _ _
  intro a ha
  rw [← hθ]
  refine derivation_eq_of_isAlgebraic_over_adjoin D θ₂ L (fun b hb => ?_) _ (fun z hz => ?_) (halg a ha)
  · rw [hθ, hL b hb, sum_eq_zero (fun s hs => by rw [hdyL s hs b hb, zero_mul]), add_zero]
  · obtain ⟨s', hs', rfl⟩ := hz
    rw [hθ, hpar s' hs', zero_add, sum_eq_single s']
    · rw [hdual s' hs' s' hs', if_pos rfl, one_mul]
    · intro s hs hne; rw [hdual s hs s' hs', if_neg hne, zero_mul]
    · intro h; exact absurd hs' h

def companionNext (xp : ℝ → Ω) {q : ℕ} (φ' : ℝ) (c z : Fin q → Ω) (t : Fin q) : Ω :=
  if h : t.val + 1 < q then z ⟨t.val + 1, h⟩
  else ∑ s : Fin q, c s * xp (((q : ℝ) - ((s : ℕ) : ℝ)) * φ') * z s

def companionPartOf (xp : ℝ → Ω) {q : ℕ} (φ' : ℝ) (c : Fin q → Ω) (ρ : Fin q → ℝ) (u : Fin q → Ω) (t : Fin q) : Ω :=
  if h : t.val + 1 < q then xp (ρ ⟨t.val + 1, h⟩ - ρ t) * u ⟨t.val + 1, h⟩
  else ∑ s : Fin q, c s * xp (((q : ℝ) - ((s : ℕ) : ℝ)) * φ' + ρ s - ρ t) * u s

structure TowerBlockData (k Ω ι : Type*) [Field k] [Field Ω] [Algebra k Ω] where

  length : ℕ

  φ' : ℝ

  coeff : Fin length → Ω

  coord : Fin length → Ω

  centre : Fin length → Ω

  ρ : Fin length → ℝ

  κ : Fin length → Ω

  remainderValue : Fin length → Ω

  lowerIdx : Finset ι

  lowerCoord : ι → Ω

  lowerCoordNext : ι → Ω

  lowerRemainderValue : ι → Ω

  derivationKillingLowerCoords : Derivation k Ω Ω

  lowerCoordDeriv : ι → Derivation k Ω Ω

  lowerField : IntermediateField k Ω

namespace TowerBlockData
variable (B : TowerBlockData k Ω ι) (xp : ℝ → Ω) (D : Derivation k Ω Ω)

def rescaledCoord (t : Fin B.length) : Ω := xp (-B.ρ t) * (B.coord t - B.centre t)

def coordNext (t : Fin B.length) : Ω := companionNext xp B.φ' B.coeff B.coord t

def centreNext (t : Fin B.length) : Ω := companionNext xp B.φ' B.coeff B.centre t

def remainder (t : Fin B.length) : Ω := D (B.coord t) - B.coordNext xp t

def lowerRemainder (s : ι) : Ω := D (B.lowerCoord s) - B.lowerCoordNext s

def centreDeriv (t : Fin B.length) (s : ι) : Ω := B.lowerCoordDeriv s (B.centre t)

def constantPart (t : Fin B.length) : Ω :=
  xp (-B.ρ t) * (B.centreNext xp t + B.remainderValue t - ∑ s ∈ B.lowerIdx, B.centreDeriv t s * B.lowerRemainderValue s - B.derivationKillingLowerCoords (B.centre t)
    - ∑ s ∈ B.lowerIdx, B.centreDeriv t s * B.lowerCoordNext s)

def companionPart (t : Fin B.length) : Ω := companionPartOf xp B.φ' B.coeff B.ρ (B.rescaledCoord xp) t

def errorPart (t : Fin B.length) : Ω :=
  xp (-B.ρ t) * (B.remainder xp D t - B.remainderValue t) - ∑ s ∈ B.lowerIdx, B.centreDeriv t s * (xp (-B.ρ t) * (B.lowerRemainder D s - B.lowerRemainderValue s))

end TowerBlockData

structure RescaledDerivHyp (B : TowerBlockData k Ω ι) (Λ : AddSubgroup ℝ) (xp : ℝ → Ω) (D : Derivation k Ω Ω) : Prop where

  monomial_zero : xp 0 = 1

  monomial_add : ∀ a ∈ Λ, ∀ b ∈ Λ, xp (a + b) = xp a * xp b

  ρ_mem : ∀ t, B.ρ t ∈ Λ

  coeff_exponent_mem : ∀ s : Fin B.length, B.coeff s ≠ 0 → ((B.length : ℝ) - ((s : ℕ) : ℝ)) * B.φ' ∈ Λ

  κ_eq : ∀ t, D (xp (B.ρ t)) = B.κ t * xp (B.ρ t)

  centre_mem_lowerField : ∀ t, B.centre t ∈ B.lowerField

  derivation_lowerField : ∀ a ∈ B.lowerField, D a = B.derivationKillingLowerCoords a + ∑ s ∈ B.lowerIdx, B.lowerCoordDeriv s a * D (B.lowerCoord s)

namespace TowerBlockData
variable {B : TowerBlockData k Ω ι} {Λ : AddSubgroup ℝ} {xp : ℝ → Ω} {D : Derivation k Ω Ω}

theorem coord_eq_centre_add (H : RescaledDerivHyp B Λ xp D) (t : Fin B.length) : B.coord t = B.centre t + xp (B.ρ t) * B.rescaledCoord xp t := by
  have h := monomial_neg_mul_self Λ xp H.monomial_zero H.monomial_add (H.ρ_mem t)
  simp only [rescaledCoord]
  linear_combination (-(B.coord t - B.centre t)) * h

theorem monomial_mul_coordNext (H : RescaledDerivHyp B Λ xp D) (t : Fin B.length) :
    xp (-B.ρ t) * B.coordNext xp t = xp (-B.ρ t) * B.centreNext xp t + B.companionPart xp t := by
  simp only [coordNext, centreNext, companionPart, companionNext, companionPartOf]
  split_ifs with h
  · rw [coord_eq_centre_add H]
    have e : xp (B.ρ ⟨t.val + 1, h⟩ - B.ρ t) = xp (-B.ρ t) * xp (B.ρ ⟨t.val + 1, h⟩) := by
      rw [sub_eq_add_neg, add_comm, H.monomial_add _ (neg_mem (H.ρ_mem t)) _ (H.ρ_mem _)]
    rw [e]; ring
  · rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases hc : B.coeff s = 0
    · simp [hc]
    · have hm := H.coeff_exponent_mem s hc
      have e : xp (((B.length : ℝ) - ((s : ℕ) : ℝ)) * B.φ' + B.ρ s - B.ρ t)
          = xp (-B.ρ t) * (xp (((B.length : ℝ) - ((s : ℕ) : ℝ)) * B.φ') * xp (B.ρ s)) := by
        rw [← H.monomial_add _ hm _ (H.ρ_mem s), ← H.monomial_add _ (neg_mem (H.ρ_mem t)) _ (add_mem hm (H.ρ_mem s))]
        congr 1; ring
      rw [e, coord_eq_centre_add H s]; ring

theorem derivation_rescaledCoord_eq (H : RescaledDerivHyp B Λ xp D) (t : Fin B.length) :
    D (B.rescaledCoord xp t) = xp (-B.ρ t) * B.coordNext xp t
      + xp (-B.ρ t) * (B.remainder xp D t - ∑ s ∈ B.lowerIdx, B.centreDeriv t s * B.lowerRemainder D s) - B.κ t * B.rescaledCoord xp t
      - xp (-B.ρ t) * (B.derivationKillingLowerCoords (B.centre t) + ∑ s ∈ B.lowerIdx, B.centreDeriv t s * B.lowerCoordNext s) :=
  ThickTowers.derivation_rescaledCoord_eq Λ xp H.monomial_zero H.monomial_add D B.lowerIdx (B.coord t) (B.centre t) (B.coordNext xp t) (B.remainder xp D t) (B.derivationKillingLowerCoords (B.centre t))
    (B.κ t) (B.rescaledCoord xp t) (B.ρ t) B.lowerCoord B.lowerCoordNext (B.lowerRemainder D) (B.centreDeriv t) (H.ρ_mem t) rfl (H.κ_eq t) rfl
    (fun _ _ => rfl) (H.derivation_lowerField _ (H.centre_mem_lowerField t))

theorem derivation_rescaledCoord_decomp (H : RescaledDerivHyp B Λ xp D) (t : Fin B.length) :
    D (B.rescaledCoord xp t) = B.constantPart xp t + B.companionPart xp t - B.κ t * B.rescaledCoord xp t + B.errorPart xp D t := by
  rw [TowerBlockData.derivation_rescaledCoord_eq H t, monomial_mul_coordNext H t]
  have hs : ∑ s ∈ B.lowerIdx, B.centreDeriv t s * (xp (-B.ρ t) * (B.lowerRemainder D s - B.lowerRemainderValue s))
      = xp (-B.ρ t) * ∑ s ∈ B.lowerIdx, B.centreDeriv t s * B.lowerRemainder D s - xp (-B.ρ t) * ∑ s ∈ B.lowerIdx, B.centreDeriv t s * B.lowerRemainderValue s := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    ring
  simp only [constantPart, errorPart]
  rw [hs]; ring

end TowerBlockData

theorem mem_monomialMulSet_iff (Λ : AddSubgroup ℝ) (xp : ℝ → Ω) (hx0 : xp 0 = 1)
    (hxm : ∀ a ∈ Λ, ∀ b ∈ Λ, xp (a + b) = xp a * xp b) (R : Subring Ω) {N : ℝ} (hN : N ∈ Λ) (z : Ω) :
    z ∈ monomialMulSet xp R N ↔ xp (-N) * z ∈ R := by
  have h1 := monomial_neg_mul_self Λ xp hx0 hxm hN
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [← mul_assoc, h1, one_mul]; exact hr
  · intro h
    refine ⟨_, h, ?_⟩
    rw [← mul_assoc, mul_comm (xp N), h1, one_mul]

theorem monomial_neg_mul_eq_div (Λ : AddSubgroup ℝ) (xp : ℝ → Ω) (hx0 : xp 0 = 1)
    (hxm : ∀ a ∈ Λ, ∀ b ∈ Λ, xp (a + b) = xp a * xp b) {ρ : ℝ} (hρ : ρ ∈ Λ) (z : Ω) :
    xp (-ρ) * z = z / xp ρ := by
  have h1 := monomial_neg_mul_self Λ xp hx0 hxm hρ
  have hne : xp ρ ≠ 0 := by intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  field_simp
  linear_combination z * h1

theorem lt_remainderExponent {φ' μ η0 b ρ N : ℝ} (hQ2 : b + φ' + μ - 2 * η0 < N) (hgap : ρ < b)
    (hη : η0 < μ / 10) (hμ : 0 < μ) :
    φ' + μ - 2 * η0 < N - ρ ∧ φ' + μ / 2 < N - ρ := by
  constructor <;> linarith

theorem lt_crossRemainderExponent {φ' μ η0 σ bp ρ N' bs ρ0 Ns : ℝ} (hQ9 : bp - η0 < N') (hQ2 : bs + φ' + μ - 2 * η0 < Ns)
    (hσ : σ ≤ η0) (hgap : ρ < bp) (hgap0 : ρ0 < bs) (hη : η0 < μ / 10) (hμ : 0 < μ) :
    (bp - ρ) + (bs - ρ0) + φ' + μ - 4 * η0 < -ρ + (N' - ρ0 - σ) + Ns ∧
      φ' + μ / 2 < -ρ + (N' - ρ0 - σ) + Ns := by
  constructor <;> linarith

namespace TowerBlockData
variable {B : TowerBlockData k Ω ι} {Λ : AddSubgroup ℝ} {xp : ℝ → Ω} {D : Derivation k Ω Ω}

theorem exists_errorPart_decomp (H : RescaledDerivHyp B Λ xp D) (R Rj1 : Subring Ω) (hR : Rj1 ≤ R)
    (Np N'p : Fin B.length → ℝ) (Ns ρ0s : ι → ℝ) (σ : ℝ)
    (hNp : ∀ t, Np t ∈ Λ) (hN'p : ∀ t, N'p t ∈ Λ) (hNs : ∀ s ∈ B.lowerIdx, Ns s ∈ Λ)
    (hρ0 : ∀ s ∈ B.lowerIdx, ρ0s s ∈ Λ) (hσ : σ ∈ Λ)
    (htay_p : ∀ t, B.remainder xp D t - B.remainderValue t ∈ monomialMulSet xp R (Np t))
    (htay_s : ∀ s ∈ B.lowerIdx, B.lowerRemainder D s - B.lowerRemainderValue s ∈ monomialMulSet xp R (Ns s))
    (hlam : ∀ t, ∀ s ∈ B.lowerIdx, B.centreDeriv t s ∈ monomialMulSet xp Rj1 (N'p t - ρ0s s - σ)) (t : Fin B.length) :
    ∃ (e0 : Ω) (es : ι → Ω), B.errorPart xp D t = e0 + ∑ s ∈ B.lowerIdx, es s ∧ e0 ∈ monomialMulSet xp R (Np t - B.ρ t) ∧
      ∀ s ∈ B.lowerIdx, es s ∈ monomialMulSet xp R (-B.ρ t + (N'p t - ρ0s s - σ) + Ns s) := by
  refine ⟨xp (-B.ρ t) * (B.remainder xp D t - B.remainderValue t),
    fun s => -(B.centreDeriv t s * (xp (-B.ρ t) * (B.lowerRemainder D s - B.lowerRemainderValue s))), ?_, ?_, ?_⟩
  · simp only [errorPart, sum_neg_distrib]; ring
  · have := monomial_mul_mem_monomialMulSet Λ xp H.monomial_add (neg_mem (H.ρ_mem t)) (hNp t) (htay_p t)
    rw [show Np t - B.ρ t = -B.ρ t + Np t by ring]; exact this
  · intro s hs
    apply neg_mem_monomialMulSet
    have hl := monomialMulSet_mono xp hR (hlam t s hs)
    have hm := monomial_mul_mem_monomialMulSet Λ xp H.monomial_add (neg_mem (H.ρ_mem t)) (hNs s hs) (htay_s s hs)
    have hlm : N'p t - ρ0s s - σ ∈ Λ := sub_mem (sub_mem (hN'p t) (hρ0 s hs)) hσ
    have := mul_mem_monomialMulSet Λ xp H.monomial_add hlm (add_mem (neg_mem (H.ρ_mem t)) (hNs s hs)) hl hm
    rw [show -B.ρ t + (N'p t - ρ0s s - σ) + Ns s = (N'p t - ρ0s s - σ) + (-B.ρ t + Ns s) by ring]
    exact this

theorem errorPart_mem_closure (H : RescaledDerivHyp B Λ xp D) (R Rj1 : Subring Ω) (hR : Rj1 ≤ R)
    (Np N'p : Fin B.length → ℝ) (Ns ρ0s : ι → ℝ) (σ : ℝ)
    (hNp : ∀ t, Np t ∈ Λ) (hN'p : ∀ t, N'p t ∈ Λ) (hNs : ∀ s ∈ B.lowerIdx, Ns s ∈ Λ)
    (hρ0 : ∀ s ∈ B.lowerIdx, ρ0s s ∈ Λ) (hσ : σ ∈ Λ)
    (htay_p : ∀ t, B.remainder xp D t - B.remainderValue t ∈ monomialMulSet xp R (Np t))
    (htay_s : ∀ s ∈ B.lowerIdx, B.lowerRemainder D s - B.lowerRemainderValue s ∈ monomialMulSet xp R (Ns s))
    (hlam : ∀ t, ∀ s ∈ B.lowerIdx, B.centreDeriv t s ∈ monomialMulSet xp Rj1 (N'p t - ρ0s s - σ))
    (μ η0 : ℝ) (bp : Fin B.length → ℝ) (bs : ι → ℝ) (hμ : 0 < μ) (hη : η0 < μ / 10)
    (hQ2p : ∀ t, bp t + B.φ' + μ - 2 * η0 < Np t) (hQ2s : ∀ s ∈ B.lowerIdx, bs s + B.φ' + μ - 2 * η0 < Ns s)
    (hQ9 : ∀ t, bp t - η0 < N'p t) (hση : σ ≤ η0)
    (hgap : ∀ t, B.ρ t < bp t) (hgap0 : ∀ s ∈ B.lowerIdx, ρ0s s < bs s) (t : Fin B.length) :
    B.errorPart xp D t ∈ AddSubmonoid.closure {z | ∃ N ∈ Λ, B.φ' + μ / 2 < N ∧ z ∈ monomialMulSet xp R N} := by
  obtain ⟨e0, es, he, h0, hs⟩ :=
    exists_errorPart_decomp H R Rj1 hR Np N'p Ns ρ0s σ hNp hN'p hNs hρ0 hσ htay_p htay_s hlam t
  rw [he]
  refine add_mem (AddSubmonoid.subset_closure ⟨_, sub_mem (hNp t) (H.ρ_mem t),
    (lt_remainderExponent (hQ2p t) (hgap t) hη hμ).2, h0⟩) (sum_mem fun s hsS => ?_)
  refine AddSubmonoid.subset_closure ⟨_, ?_, (lt_crossRemainderExponent (hQ9 t) (hQ2s s hsS) hση (hgap t) (hgap0 s hsS) hη hμ).2,
    hs s hsS⟩
  exact add_mem (add_mem (neg_mem (H.ρ_mem t)) (sub_mem (sub_mem (hN'p t) (hρ0 s hsS)) hσ)) (hNs s hsS)

theorem constantPart_mem_lowerField (H : RescaledDerivHyp B Λ xp D)
    (hxp : ∀ t, xp (-B.ρ t) ∈ B.lowerField)
    (hc : ∀ s : Fin B.length, B.coeff s ≠ 0 → B.coeff s ∈ B.lowerField ∧ xp (((B.length : ℝ) - ((s : ℕ) : ℝ)) * B.φ') ∈ B.lowerField)
    (hevr : ∀ t, B.remainderValue t ∈ B.lowerField) (hevrs : ∀ s ∈ B.lowerIdx, B.lowerRemainderValue s ∈ B.lowerField)
    (hpar : ∀ t, B.derivationKillingLowerCoords (B.centre t) ∈ B.lowerField) (hlam : ∀ t, ∀ s ∈ B.lowerIdx, B.centreDeriv t s ∈ B.lowerField)
    (hnxt : ∀ s ∈ B.lowerIdx, B.lowerCoordNext s ∈ B.lowerField) (t : Fin B.length) : B.constantPart xp t ∈ B.lowerField := by
  have hA : B.centreNext xp t ∈ B.lowerField := by
    simp only [centreNext, companionNext]
    split_ifs with h
    · exact H.centre_mem_lowerField _
    · refine sum_mem fun s _ => ?_
      by_cases h0 : B.coeff s = 0
      · simp [h0]
      · exact mul_mem (mul_mem (hc s h0).1 (hc s h0).2) (H.centre_mem_lowerField s)
  simp only [constantPart]
  refine mul_mem (hxp t) (sub_mem (sub_mem (sub_mem (add_mem hA (hevr t)) ?_) (hpar t)) ?_)
  · exact sum_mem fun s hs => mul_mem (hlam t s hs) (hevrs s hs)
  · exact sum_mem fun s hs => mul_mem (hlam t s hs) (hnxt s hs)

end TowerBlockData

def companionMatrix {q : ℕ} (c : Fin q → Ω) : Matrix (Fin q) (Fin q) Ω :=
  fun t s => if h : t.val + 1 < q then (if s = ⟨t.val + 1, h⟩ then 1 else 0) else c s

theorem companionPartOf_eq_monomial_mul_mulVec (xp : ℝ → Ω) {q : ℕ} (φ' ρj : ℝ) (c : Fin q → Ω) (ρ : Fin q → ℝ) (u : Fin q → Ω)
    (hpat : ∀ t : Fin q, ρ t = ρj + ((t : ℕ) : ℝ) * φ') (t : Fin q) :
    companionPartOf xp φ' c ρ u t = xp φ' * (companionMatrix c).mulVec u t := by
  simp only [companionPartOf, companionMatrix, Matrix.mulVec, dotProduct]
  split_ifs with h
  · simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    congr 2
    rw [hpat, hpat]; push_cast; ring
  · rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have ht : t.val + 1 = q := by have := t.isLt; omega
    have ht' : ((t : ℕ) : ℝ) = (q : ℝ) - 1 := by
      have : ((t.val + 1 : ℕ) : ℝ) = (q : ℝ) := by rw [ht]
      push_cast at this; linarith
    have e : ((q : ℝ) - ((s : ℕ) : ℝ)) * φ' + ρ s - ρ t = φ' := by
      rw [hpat, hpat, ht']; ring
    rw [e]; ring

theorem monomial_neg_mul_companionPartOf (Λ : AddSubgroup ℝ) (xp : ℝ → Ω) (hx0 : xp 0 = 1)
    (hxm : ∀ a ∈ Λ, ∀ b ∈ Λ, xp (a + b) = xp a * xp b) {q : ℕ} (φ' ρj : ℝ) (hφ : φ' ∈ Λ)
    (c : Fin q → Ω) (ρ : Fin q → ℝ) (u : Fin q → Ω)
    (hpat : ∀ t : Fin q, ρ t = ρj + ((t : ℕ) : ℝ) * φ') (t : Fin q) :
    xp (-φ') * companionPartOf xp φ' c ρ u t = (companionMatrix c).mulVec u t := by
  rw [companionPartOf_eq_monomial_mul_mulVec xp φ' ρj c ρ u hpat t, ← mul_assoc, monomial_neg_mul_self Λ xp hx0 hxm hφ, one_mul]

theorem companionPartOf_last_of_coeff_zero (xp : ℝ → Ω) {q : ℕ} (φ' : ℝ) (c : Fin q → Ω) (ρ : Fin q → ℝ) (u : Fin q → Ω)
    (hc : ∀ s, c s = 0) (t : Fin q) (h : ¬ t.val + 1 < q) : companionPartOf xp φ' c ρ u t = 0 := by
  simp [companionPartOf, h, hc]

theorem companionPartOf_succ (xp : ℝ → Ω) {q : ℕ} (φ' : ℝ) (c : Fin q → Ω) (ρ : Fin q → ℝ) (u : Fin q → Ω)
    (t : Fin q) (h : t.val + 1 < q) :
    companionPartOf xp φ' c ρ u t = xp (ρ ⟨t.val + 1, h⟩ - ρ t) * u ⟨t.val + 1, h⟩ := by
  simp [companionPartOf, h]

theorem exponent_succ_sub_of_gap_decreasing {q : ℕ} (φ' β : ℝ) (b ρ : Fin q → ℝ) (hb : ∀ t : Fin q, b t = β + ((t : ℕ) : ℝ) * φ')
    (t : Fin q) (h : t.val + 1 < q) (hdec : b ⟨t.val + 1, h⟩ - ρ ⟨t.val + 1, h⟩ < b t - ρ t) :
    ρ ⟨t.val + 1, h⟩ - ρ t = φ' + (b t - ρ t) - (b ⟨t.val + 1, h⟩ - ρ ⟨t.val + 1, h⟩) ∧
      φ' < ρ ⟨t.val + 1, h⟩ - ρ t := by
  have e : b ⟨t.val + 1, h⟩ - b t = φ' := by rw [hb, hb]; push_cast; ring
  constructor <;> linarith

example : RescaledDerivHyp (k := ℚ) (Ω := ℚ) (ι := Fin 1)
    { length := 2, φ' := 1, coeff := fun _ => 1, coord := fun _ => 1, centre := fun _ => 0, ρ := fun _ => 0, κ := fun _ => 0,
      remainderValue := fun _ => 0, lowerIdx := Finset.univ, lowerCoord := fun _ => 1, lowerCoordNext := fun _ => 0, lowerRemainderValue := fun _ => 0,
      derivationKillingLowerCoords := 0, lowerCoordDeriv := fun _ => 0, lowerField := ⊤ } ⊤ (fun _ => 1) 0 where
  monomial_zero := rfl
  monomial_add := fun _ _ _ _ => by simp
  ρ_mem := fun _ => AddSubgroup.mem_top _
  coeff_exponent_mem := fun _ _ => AddSubgroup.mem_top _
  κ_eq := fun _ => by simp
  centre_mem_lowerField := fun _ => IntermediateField.mem_top
  derivation_lowerField := fun _ _ => by simp

end Foliation.Curves.Local.ThickTowers
