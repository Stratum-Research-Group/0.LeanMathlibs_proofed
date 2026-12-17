import LargeCharacteristic.LimitLemma.Hasse.ExpansionSmall

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

namespace ExpansionHasse

open ExpansionSmall

variable {p n : ℕ} (S : Setting.{u} p n)

private theorem degree_add_of_mem {μ : Fin n →₀ ℕ} {x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)}
    (hx : x ∈ Finset.HasAntidiagonal.antidiagonal μ) : x.1.degree + x.2.degree = μ.degree := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx, map_add]

theorem algebraMap_mem_maximalIdeal [IsLocalRing (Oint S)] {a : PowerSeries S.k}
    (ha : PowerSeries.constantCoeff a = 0) :
    algebraMap (PowerSeries S.k) (Oint S) a ∈ IsLocalRing.maximalIdeal (Oint S) := by
  have hmax := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := PowerSeries S.k)
    (IsLocalRing.maximalIdeal (Oint S))
  have heq := IsLocalRing.eq_maximalIdeal hmax
  have hmem : a ∈ IsLocalRing.maximalIdeal (PowerSeries S.k) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff, ha]
    exact not_isUnit_zero
  rw [← heq] at hmem
  exact hmem

theorem mk_mem_maximalIdeal [IsLocalRing (Oint S)] {x : S.K'}
    (hx : IsIntegral (PowerSeries S.k) x)
    (hnu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → x * y ≠ 1) :
    (⟨x, (mem_integralClosure_iff _ _).2 hx⟩ : Oint S) ∈ IsLocalRing.maximalIdeal (Oint S) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  exact hnu y ((mem_integralClosure_iff _ _).1 y.2) (by
    have h1 := congrArg (fun z : Oint S => (z : S.K')) hy
    simpa using h1)

theorem mul_ne_one_of_mem_maximalIdeal [IsLocalRing (Oint S)] {z : Oint S}
    (hz : z ∈ IsLocalRing.maximalIdeal (Oint S)) (y : S.K') (hy : IsIntegral (PowerSeries S.k) y) :
    (z : S.K') * y ≠ 1 := by
  intro h
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hz
  apply hz
  exact isUnit_iff_exists_inv.2 ⟨⟨y, (mem_integralClosure_iff _ _).2 hy⟩, Subtype.ext (by simpa using h)⟩

variable {S}

theorem io_mem_small_zero (hio : S.IsExpansion S.io) (M : Ideal (Oint S)) (g : S.Lam) :
    S.io g ∈ Small S M 0 :=
  (mem_small_zero_iff S).2 fun c => hio.isIntegral_coeff g c

theorem io_mem_small_one [IsLocalRing (Oint S)] (hio : S.IsExpansion S.io) {g : S.Lam}
    (hg : PowerSeries.constantCoeff (constantCoeff g) = 0) :
    S.io g ∈ Small S (IsLocalRing.maximalIdeal (Oint S)) 1 := by
  have hC : PowerSeries.constantCoeff (constantCoeff g) = 0 := hg
  rw [HasseRing.eq_C_add_sum_X_mul_peel g, map_add, map_sum, hio.apply_C]
  refine add_mem ?_ (AddSubgroup.sum_mem _ fun j _ => ?_)
  · exact C_mem_small_one S (algebraMap_mem_maximalIdeal S hC)
  · rw [map_mul, hio.apply_X]
    have h1 : (C (S.xi j) + X j : S.BB) ∈ Small S (IsLocalRing.maximalIdeal (Oint S)) 1 :=
      add_mem (C_mem_small_one S (mk_mem_maximalIdeal S (S.xi_isIntegral j) (S.xi_nonunit j)))
        (X_mem_small_one S _ j)
    have h2 := mul_mem_small S h1 (io_mem_small_zero hio _ (HasseRing.peel j g))
    rwa [Nat.add_zero] at h2

theorem ev_mem_maximalIdeal [IsLocalRing (Oint S)] (hio : S.IsExpansion S.io)
    {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc) (i : Fin n) :
    ∃ z ∈ IsLocalRing.maximalIdeal (Oint S), (z : S.K') = S.ev (Xc i) := by
  have hred : PowerSeries.constantCoeff (constantCoeff (Xc i)) = 0 := by
    have h1 := hX.mem_maximalIdeal i
    rw [mem_seriesMaximalIdeal] at h1
    rw [← h1]
    simp [Setting.red]
  obtain ⟨z, hz, ez⟩ := (mem_small_iff S).1 (io_mem_small_one hio hred) 0
  refine ⟨z, by simpa using hz, ?_⟩
  rw [ez, coeff_zero_eq_constantCoeff_apply]
  rfl

variable (S)

theorem algEquiv_C (ρ : S.BB ≃ₐ[S.K'] S.BB) (a : S.K') : ρ (C a) = C a := by
  have h1 := ρ.commutes a
  rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h1

theorem algEquiv_mem_small_zero (M : Ideal (Oint S)) (ρ : S.BB ≃ₐ[S.K'] S.BB)
    (hρ : ∀ i, ρ (X i) ∈ Small S M 0) {F : S.BB} (hF : F ∈ Small S M 0) :
    ρ F ∈ Small S M 0 := by
  have hρm : ∀ i, ρ (X i) ∈ seriesMaximalIdeal (Fin n) S.K' := fun i => by
    have h1 := FormalInverseFunction.algEquiv_mem_pow ρ (n := 1) (g := X i)
      (by rw [pow_one]; exact X_mem_seriesMaximalIdeal i)
    rwa [pow_one] at h1
  have key : ∀ N : ℕ, ∀ F ∈ Small S M 0, ∃ G ∈ Small S M 0,
      ρ F - G ∈ seriesMaximalIdeal (Fin n) S.K' ^ N := by
    intro N
    induction N with
    | zero =>
      intro F _
      exact ⟨0, zero_mem _, by simp⟩
    | succ N ih =>
      intro F hF
      have hpeel : ∀ j, HasseRing.peel j F ∈ Small S M 0 := fun j => by
        rw [mem_small_zero_iff] at hF ⊢
        intro d
        rw [HasseRing.coeff_peel]
        split_ifs
        · exact hF _
        · exact isIntegral_zero
      choose G hG hGR using fun j => ih _ (hpeel j)
      have hC0 : (C (constantCoeff F) : S.BB) ∈ Small S M 0 := by
        rw [mem_small_zero_iff] at hF ⊢
        intro c
        classical
        rw [coeff_C]
        split_ifs
        · have h1 := hF 0
          rwa [coeff_zero_eq_constantCoeff_apply] at h1
        · exact isIntegral_zero
      refine ⟨C (constantCoeff F) + ∑ j, ρ (X j) * G j,
        add_mem hC0 (AddSubgroup.sum_mem _ fun j _ => ?_), ?_⟩
      · have h1 := mul_mem_small S (hρ j) (hG j)
        rwa [Nat.add_zero] at h1
      · have hdec : ρ F = C (constantCoeff F) + ∑ j, ρ (X j) * ρ (HasseRing.peel j F) := by
          conv_lhs => rw [HasseRing.eq_C_add_sum_X_mul_peel F]
          rw [map_add, map_sum, algEquiv_C]
          simp only [map_mul]
        rw [hdec, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Ideal.sum_mem _ fun j _ => ?_
        rw [← mul_sub, pow_succ']
        exact Ideal.mul_mem_mul (hρm j) (hGR j)
  rw [mem_small_zero_iff]
  intro c
  obtain ⟨G, hG, hGR⟩ := key (c.degree + 1) F hF
  have h1 : (((c.degree + 1 : ℕ)) : ℕ∞) ≤ (ρ F - G).order :=
    (le_seriesOrder_iff_mem_pow _ _).2 hGR
  have h2 : coeff c (ρ F - G) = 0 :=
    coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) h1)
  rw [map_sub, sub_eq_zero] at h2
  rw [h2]
  exact (mem_small_zero_iff S).1 hG c

theorem expansion_hasseDerivRing {M : Ideal (Oint S)} (hM : ⨅ i, M ^ i = ⊥)
    {c : Fin n → S.K'} (hc : ∀ i, ∃ z ∈ M, (z : S.K') = c i) (E : S.Lam →+* S.BB)
    (hEC : ∀ a, E (C a) = C (algebraMap (PowerSeries S.k) S.K' a))
    (hEX : ∀ i, E (X i) = C (c i) + X i)
    (hEint : ∀ g e, IsIntegral (PowerSeries S.k) (coeff e (E g))) (μ : Fin n →₀ ℕ)
    (h : S.Lam) : E (hasseDerivRing μ h) = hasseDerivRing μ (E h) := by
  classical
  let D : (Fin n →₀ ℕ) → S.Lam →+ S.BB := fun ν =>
    { toFun := fun f => E (hasseDerivRing ν f) - hasseDerivRing ν (E f)
      map_zero' := by simp only [HasseRing.hasseDerivRing_zero_right, map_zero, sub_self]
      map_add' := fun f g => by
        simp only [HasseRing.hasseDerivRing_add, map_add]
        abel }
  have hDapp : ∀ ν f, D ν f = E (hasseDerivRing ν f) - hasseDerivRing ν (E f) := fun _ _ => rfl
  have hXsmall : ∀ j, E (X j) ∈ Small S M 1 := fun j => by
    rw [hEX]
    obtain ⟨z, hz, ez⟩ := hc j
    rw [← ez]
    exact add_mem (C_mem_small_one S hz) (X_mem_small_one S M j)
  have hEsmall : ∀ g, E g ∈ Small S M 0 := fun g => (mem_small_zero_iff S).2 (hEint g)
  have hq : ∀ ν j, E (hasseDerivRing ν (X j)) = hasseDerivRing ν (E (X j)) := fun ν j => by
    rw [hEX, HasseRing.hasseDerivRing_add, HasseRing.hasseDerivRing_C,
      HasseRing.hasseDerivRing_X, HasseRing.hasseDerivRing_X]
    split_ifs <;> simp [hEX]
  have hCcase : ∀ ν a, D ν (C a) = 0 := fun ν a => by
    rw [hDapp, hEC, HasseRing.hasseDerivRing_C, HasseRing.hasseDerivRing_C]
    split_ifs <;> simp [hEC]
  have hXcase : ∀ ν j P, D ν (X j * P) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal ν,
      E (hasseDerivRing x.1 (X j)) * D x.2 P := by
    intro ν j P
    have h1 : E (hasseDerivRing ν (X j * P)) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal ν,
        E (hasseDerivRing x.1 (X j)) * E (hasseDerivRing x.2 P) := by
      rw [HasseRing.hasseDerivRing_mul, map_sum]
      simp only [map_mul]
    have h2 : hasseDerivRing ν (E (X j * P)) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal ν,
        E (hasseDerivRing x.1 (X j)) * hasseDerivRing x.2 (E P) := by
      rw [map_mul, HasseRing.hasseDerivRing_mul]
      simp only [← hq]
    rw [hDapp, h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hDapp, mul_sub]
  have key : ∀ N ν f, D ν f ∈ Small S M N := by
    intro N
    induction N with
    | zero =>
      intro ν f
      rw [hDapp]
      exact sub_mem (hEsmall _) (hasseDerivRing_mem_small_zero S (hEsmall f) ν)
    | succ N ih =>
      have inner : ∀ d (ν : Fin n →₀ ℕ), ν.degree = d → ∀ f, D ν f ∈ Small S M (N + 1) := by
        intro d
        induction d using Nat.strong_induction_on with
        | _ d ihd =>
          intro ν hν f
          rw [HasseRing.eq_C_add_sum_X_mul_peel f, map_add, map_sum, hCcase, zero_add]
          refine AddSubgroup.sum_mem _ fun j _ => ?_
          rw [hXcase]
          refine AddSubgroup.sum_mem _ fun x hx => ?_
          have hdeg := degree_add_of_mem hx
          by_cases hx1 : x.1 = 0
          · have hx2 : x.2 = ν := by
              have h3 := (Finset.HasAntidiagonal.mem_antidiagonal).1 hx
              rwa [hx1, zero_add] at h3
            rw [hx1, HasseRing.hasseDerivRing_zero_left, hx2]
            have h4 := mul_mem_small S (hXsmall j) (ih ν (HasseRing.peel j f))
            rwa [add_comm] at h4
          · have hx1d : 1 ≤ x.1.degree :=
              Nat.one_le_iff_ne_zero.2 fun h0 => hx1 ((Finsupp.degree_eq_zero_iff _).1 h0)
            have h4 := mul_mem_small S (hEsmall (hasseDerivRing x.1 (X j)))
              (ihd x.2.degree (by omega) x.2 rfl (HasseRing.peel j f))
            rwa [zero_add] at h4
      exact fun ν f => inner _ ν rfl f
  exact sub_eq_zero.1 (eq_zero_of_forall_mem_small S hM fun N => key N μ h)

end ExpansionHasse

end LimitLemma

end LargeCharacteristic

end
