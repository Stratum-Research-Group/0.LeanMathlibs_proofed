import LargeCharacteristic.Mixed.LogGerm.BaseChange
import LargeCharacteristic.Mixed.LogGerm.SpecialSteps
import LargeCharacteristic.Mixed.LogDescent.Defs
import LargeCharacteristic.Invariant.Specialization
import LargeCharacteristic.LocalInvariant.PlusChain
import LargeCharacteristic.LocalInvariant.SemicontinuityLemmas
import LargeCharacteristic.LocalInvariant.PrimeCompletion
import LargeCharacteristic.LocalInvariant.LengthBounds
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Mixed.RegularMixed
import LargeCharacteristic.Excellent.Generic
import LargeCharacteristic.LocalInvariant.Completion
import LargeCharacteristic.LocalInvariant.BaseChangeCore
import LargeCharacteristic.Excellent.Unmixed
import LargeCharacteristic.Excellent.CompletionFacts

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section Special

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

private theorem logSpecial_card_le (hD : IsLogGerm D e p₀ N₀) : s + 1 ≤ N₀ := by
  obtain ⟨n₀, hn₀, hdim, -⟩ := hD.equidimensional
  have hq := hD.dim_quotient
  have hle : Ideal.span (Set.range e) ≤ maximalIdeal D := by
    rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact hD.mem_maximalIdeal j
  have hne : Ideal.span (Set.range e) ≠ ⊤ := fun h =>
    (IsLocalRing.maximalIdeal.isMaximal D).ne_top (top_le_iff.mp (h ▸ hle))
  have : Nontrivial (D ⧸ Ideal.span (Set.range e)) := Ideal.Quotient.nontrivial_iff.mpr hne
  have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (D ⧸ Ideal.span (Set.range e)) :=
    ringKrullDim_nonneg_of_nontrivial
  rw [hdim] at hq
  have h1 : ((s : ℕ) : WithBot ℕ∞) ≤ ((n₀ : ℕ) : WithBot ℕ∞) := by
    calc ((s : ℕ) : WithBot ℕ∞) = 0 + ((s : ℕ) : WithBot ℕ∞) := (zero_add _).symm
      _ ≤ ringKrullDim (D ⧸ Ideal.span (Set.range e)) + ((s : ℕ) : WithBot ℕ∞) :=
        add_le_add h0 le_rfl
      _ = _ := hq
  have : s ≤ n₀ := by exact_mod_cast h1
  omega

private theorem logSpecial_psi_extend {N : ℕ} (g : Gauge N) (y : Ideal D)
    (ε : Fin (logSupportIn e y).card → ℝ) (hε : ∀ k, 0 ≤ ε k) (hs : s ≤ N) :
    g.psi (logExtendByZero e y ε) = g.psi ε := by
  classical
  let E : Fin (logSupportIn e y).card ⊕ {j : Fin s // j ∉ logSupportIn e y} ≃ Fin s :=
    (Equiv.sumCongr ((logSupportIn e y).orderIsoOfFin rfl).toEquiv (Equiv.refl _)).trans
      (Equiv.sumCompl fun j => j ∈ logSupportIn e y)
  have hcomp : logExtendByZero e y ε ∘ E = Sum.elim ε 0 := by
    funext t
    rcases t with k | ⟨j, hj⟩
    · show logExtendByZero e y ε (((logSupportIn e y).orderIsoOfFin rfl k : logSupportIn e y) :
        Fin s) = ε k
      unfold logExtendByZero
      rw [dif_pos ((logSupportIn e y).orderIsoOfFin rfl k).2]
      simp only [Subtype.coe_eta, OrderIso.symm_apply_apply]
    · show logExtendByZero e y ε (j : Fin s) = 0
      unfold logExtendByZero
      rw [dif_neg hj]
  rw [← g.psi_comp_equiv E, hcomp]
  refine g.psi_sum_elim_zero hε ?_
  have h1 : Fintype.card (Fin (logSupportIn e y).card) +
      Fintype.card {j : Fin s // j ∉ logSupportIn e y} = s := by
    rw [← Fintype.card_sum, Fintype.card_congr E, Fintype.card_fin]
  omega

private theorem logSpecial_extend_restrict (y : Ideal D) (ε : Fin s → ℝ)
    (hε : ∀ j, j ∉ logSupportIn e y → ε j = 0) :
    logExtendByZero e y (fun k => ε ((logSupportIn e y).orderEmbOfFin rfl k)) = ε := by
  funext j
  unfold logExtendByZero
  split_ifs with h
  · show ε ((logSupportIn e y).orderEmbOfFin rfl (((logSupportIn e y).orderIsoOfFin rfl).symm
      ⟨j, h⟩)) = ε j
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  · exact (hε j h).symm

private theorem logSpecial_iso_symm (y : Ideal D) (k : Fin (logSupportIn e y).card)
    (h : (logSupportIn e y).orderEmbOfFin rfl k ∈ logSupportIn e y) :
    ((logSupportIn e y).orderIsoOfFin rfl).symm ⟨(logSupportIn e y).orderEmbOfFin rfl k, h⟩ = k := by
  rw [OrderIso.symm_apply_eq]
  ext
  simp [Finset.coe_orderIsoOfFin_apply]

private theorem logSpecial_sum_support {M : Type*} [AddCommMonoid M] (y : Ideal D)
    (F : Fin s → M) (hF : ∀ j, j ∉ logSupportIn e y → F j = 0) :
    ∑ j, F j = ∑ k, F ((logSupportIn e y).orderEmbOfFin rfl k) := by
  rw [← Finset.sum_subset (Finset.subset_univ (logSupportIn e y)) (fun j _ hj => hF j hj),
    ← Finset.sum_coe_sort (logSupportIn e y),
    ← Equiv.sum_comp ((logSupportIn e y).orderIsoOfFin rfl).toEquiv]
  simp [Finset.coe_orderIsoOfFin_apply]

private theorem logSpecial_prod_support {M : Type*} [CommMonoid M] (y : Ideal D)
    (F : Fin s → M) (hF : ∀ j, j ∉ logSupportIn e y → F j = 1) :
    ∏ j, F j = ∏ k, F ((logSupportIn e y).orderEmbOfFin rfl k) := by
  rw [← Finset.prod_subset (Finset.subset_univ (logSupportIn e y)) (fun j _ hj => hF j hj),
    ← Finset.prod_coe_sort (logSupportIn e y),
    ← Equiv.prod_comp ((logSupportIn e y).orderIsoOfFin rfl).toEquiv]
  simp [Finset.coe_orderIsoOfFin_apply]

private theorem logSpecial_isUnit_of_not_mem (y : Ideal D) [y.IsPrime] {z : D} (hz : z ∉ y) :
    IsUnit (algebraMap D (logCompletion (Localization.AtPrime y)) z) := by
  rw [IsScalarTower.algebraMap_apply D (Localization.AtPrime y)
    (logCompletion (Localization.AtPrime y))]
  exact (IsLocalization.map_units (Localization.AtPrime y) (⟨z, hz⟩ : y.primeCompl)).map _

private theorem logSpecial_filtration_map (y : Ideal D) [y.IsPrime] {m a : ℕ} (x : Fin m → D)
    (Y : Fin a → D) (w : Fin a → ℚ) (ε : Fin (logSupportIn e y).card → ℝ) (r : ℝ) :
    logFiltration (e := logSubFamily e y)
        (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i))
        (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) w ε r =
      (logFiltration (e := e) x Y w (logExtendByZero e y ε) r).map
        (algebraMap D (logCompletion (Localization.AtPrime y))) := by
  classical
  set ι := algebraMap D (logCompletion (Localization.AtPrime y)) with hι
  have hmemJ : ∀ k, ((logSupportIn e y).orderEmbOfFin rfl k) ∈ logSupportIn e y :=
    fun k => (logSupportIn e y).orderEmbOfFin_mem rfl k
  have hext : ∀ k, logExtendByZero e y ε ((logSupportIn e y).orderEmbOfFin rfl k) = ε k :=
    fun k => by
      unfold logExtendByZero
      rw [dif_pos (hmemJ k)]
      rw [logSpecial_iso_symm]
  have hext0 : ∀ j, j ∉ logSupportIn e y → logExtendByZero e y ε j = 0 := fun j hj => by
    unfold logExtendByZero; rw [dif_neg hj]
  unfold logFiltration
  rw [Ideal.map_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨α, β, γ', hr, rfl⟩
    let γ : Fin s → ℕ := fun j => if h : j ∈ logSupportIn e y then
      γ' (((logSupportIn e y).orderIsoOfFin rfl).symm ⟨j, h⟩) else 0
    have hγ : ∀ k, γ ((logSupportIn e y).orderEmbOfFin rfl k) = γ' k := fun k => by
      simp only [γ]
      rw [dif_pos (hmemJ k)]
      rw [logSpecial_iso_symm]
    have hγ0 : ∀ j, j ∉ logSupportIn e y → γ j = 0 := fun j hj => by
      simp only [γ]; rw [dif_neg hj]
    refine Ideal.subset_span ⟨(∏ i, x i ^ α i) * (∏ j, Y j ^ β j) * ∏ j, e j ^ γ j,
      ⟨α, β, γ, ?_, rfl⟩, ?_⟩
    · have hs : ∑ j, (γ j : ℝ) * logExtendByZero e y ε j = ∑ k, (γ' k : ℝ) * ε k := by
        rw [logSpecial_sum_support y _ fun j hj => by rw [hγ0 j hj]; simp]
        exact Finset.sum_congr rfl fun k _ => by rw [hγ, hext]
      rw [hs]; exact hr
    · simp only [map_mul, map_prod, map_pow]
      congr 1
      rw [logSpecial_prod_support y _ fun j hj => by rw [hγ0 j hj, pow_zero]]
      exact Finset.prod_congr rfl fun k _ => by rw [hγ]; rfl
  · rw [Ideal.span_le]
    rintro _ ⟨_, ⟨α, β, γ, hr, rfl⟩, rfl⟩
    let G : Fin s → logCompletion (Localization.AtPrime y) := fun j => ι (e j) ^ γ j
    let G₁ : Fin s → logCompletion (Localization.AtPrime y) :=
      fun j => if j ∈ logSupportIn e y then G j else 1
    let G₂ : Fin s → logCompletion (Localization.AtPrime y) :=
      fun j => if j ∈ logSupportIn e y then 1 else G j
    have hG : ∏ j, G j = (∏ j, G₁ j) * ∏ j, G₂ j := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [G₁, G₂]
      split_ifs <;> simp
    have hG₂ : IsUnit (∏ j, G₂ j) := by
      refine Finset.prod_induction _ IsUnit (fun _ _ h1 h2 => h1.mul h2) isUnit_one
        fun j _ => ?_
      simp only [G₂]
      split_ifs with hj
      · exact isUnit_one
      · refine (logSpecial_isUnit_of_not_mem y ?_).pow _
        intro hy
        exact hj (by simp [logSupportIn, hy])
    have hG₁ : ∏ j, G₁ j = ∏ k, logSubFamily e y k ^ γ ((logSupportIn e y).orderEmbOfFin rfl k) := by
      rw [logSpecial_prod_support y _ fun j hj => by simp only [G₁]; rw [if_neg hj]]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [G₁, G]
      rw [if_pos (hmemJ k)]
      rfl
    have hgen : (∏ i, ι (x i) ^ α i) * (∏ j, ι (Y j) ^ β j) *
        ∏ k, logSubFamily e y k ^ γ ((logSupportIn e y).orderEmbOfFin rfl k) ∈
        Ideal.span {g | ∃ (α : Fin m → ℕ) (β : Fin a → ℕ) (γ : Fin (logSupportIn e y).card → ℕ),
          r ≤ ∑ i, (α i : ℝ) + ∑ j, (β j : ℝ) * (w j : ℝ) + ∑ j, (γ j : ℝ) * ε j ∧
            g = (∏ i, ι (x i) ^ α i) * (∏ j, ι (Y j) ^ β j) *
              ∏ j, logSubFamily e y j ^ γ j} := by
      refine Ideal.subset_span ⟨α, β, fun k => γ ((logSupportIn e y).orderEmbOfFin rfl k), ?_, rfl⟩
      have hs : ∑ j, (γ j : ℝ) * logExtendByZero e y ε j =
          ∑ k, (γ ((logSupportIn e y).orderEmbOfFin rfl k) : ℝ) * ε k := by
        rw [logSpecial_sum_support y _ fun j hj => by rw [hext0 j hj, mul_zero]]
        exact Finset.sum_congr rfl fun k _ => by rw [hext]
      rw [← hs]; exact hr
    have heq : ι ((∏ i, x i ^ α i) * (∏ j, Y j ^ β j) * ∏ j, e j ^ γ j) =
        ((∏ i, ι (x i) ^ α i) * (∏ j, ι (Y j) ^ β j) *
          ∏ k, logSubFamily e y k ^ γ ((logSupportIn e y).orderEmbOfFin rfl k)) *
          ∏ j, G₂ j := by
      simp only [map_mul, map_prod, map_pow]
      rw [show ∏ j, ι (e j) ^ γ j = ∏ j, G j from rfl, hG, hG₁]
      ring
    rw [SetLike.mem_coe, heq]
    exact Ideal.mul_mem_right _ _ hgen

private theorem logSpecial_io_le_iff {μ μ' : ℕ} {c c' i i' : ℝ≥0∞} :
    logIoValue μ (toLex (c, i)) ≤ logIoValue μ' (toLex (c', i')) ↔
      μ' < μ ∨ (μ = μ' ∧ (c < c' ∨ (c = c' ∧ i ≤ i'))) := by
  unfold logIoValue
  rw [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex]
  simp only [OrderDual.toDual_lt_toDual, OrderDual.toDual_inj]

private theorem logSpecial_io_eq_iff {μ μ' : ℕ} {c c' i i' : ℝ≥0∞} :
    logIoValue μ (toLex (c, i)) = logIoValue μ' (toLex (c', i')) ↔
      μ = μ' ∧ c = c' ∧ i = i' := by
  unfold logIoValue
  simp only [toLex_inj, Prod.mk.injEq, OrderDual.toDual_inj]

private theorem logSpecial_core [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀) (hg : ∀ p, p₀ ≤ p → g.Good p)
    (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y)
    (hy : ringKrullDim (D ⧸ y) = 1 ∨ (y = logPStar D e g g ∧
      logEpStar D e g g ≠ 0))
    (hμ : logMu (logCompletion (Localization.AtPrime y)) (logSubFamily e y) = logMu D e)
    (hc : logInv1 (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g = logInv1 D e g)
    {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
    (hL : IsLogGermLift (e := e) g x Y u w)
    (hopt : ∀ (m' a' f' : ℕ) (x' : Fin m' → D) (Y' : Fin a' → D) (u' : Fin f' → D)
      (w' : Fin a' → ℚ), IsLogGermLift (e := e) g x' Y' u' w' →
        logOmega (e := e) x' Y' w' ⊆ logOmega (e := e) x Y w) :
    (∀ i, x i ∈ y) ∧ (∀ j, Y j ∈ y) ∧
      ∃ (f' : ℕ) (u' : Fin f' → logCompletion (Localization.AtPrime y)),
        IsLogGermLift (e := logSubFamily e y) g
          (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i))
          (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) u' w ∧
        logOmegaStar (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g =
          logOmega (e := logSubFamily e y)
            (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i))
            (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) w ∧
        logOmegaStar (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g =
          {ε | logExtendByZero e y ε ∈ logOmegaStar D e g} := by
  obtain ⟨hx, hY, f', u', hLy⟩ := logSpecialStep_lift g hg hD y hJ hy hμ hc hL hopt
  have hΩL : logOmegaStar D e g = logOmega (e := e) x Y w :=
    Set.Subset.antisymm (fun ε ⟨m', a', f', x', Y', u', w', hL', hε⟩ =>
      hopt m' a' f' x' Y' u' w' hL' hε) (fun ε hε => ⟨m, a, f, x, Y, u, w, hL, hε⟩)
  have hopt' := logSpecialStep_optimal g hg hD y hJ hy hμ hc hL hopt u' hLy
  have hΩ' : logOmegaStar (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g =
      logOmega (e := logSubFamily e y)
        (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i))
        (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) w :=
    Set.Subset.antisymm (fun ε ⟨m', a', f'', x', Y', u'', w', hL', hε⟩ =>
      hopt' m' a' f'' x' Y' u'' w' hL' hε) (fun ε hε => ⟨_, _, _, _, _, _, _, hLy, hε⟩)
  refine ⟨hx, hY, f', u', hLy, hΩ', ?_⟩
  rw [hΩ', logSpecialStep_omega g hg hD y hJ hy hμ hc hL hopt u' hLy, hΩL]

private theorem logSpecial_inv2 [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀) (hg : ∀ p, p₀ ≤ p → g.Good p)
    (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y)
    (hΩ : logOmegaStar (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g =
      {ε | logExtendByZero e y ε ∈ logOmegaStar D e g}) :
    logInv2 D e g g ≤ logInv2 (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g g ∧
      (logInv2 (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g g =
          logInv2 D e g g ↔ ∀ j, logEpStar D e g g j ≠ 0 → e j ∈ y) ∧
      ((∀ j, logEpStar D e g g j ≠ 0 → e j ∈ y) → ∀ k,
        logEpStar (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g g k =
          logEpStar D e g g ((logSupportIn e y).orderEmbOfFin rfl k)) := by
  have hD' := logSpecial_isLogGerm hD y hJ
  have hgD : g.Good (ringChar (ResidueField D)) := hg _ hD.le_residueChar
  have hgD' : g.Good (ringChar (ResidueField (logCompletion (Localization.AtPrime y)))) :=
    hg _ hD'.le_residueChar
  have hsN : s ≤ N₀ := by have := logSpecial_card_le hD; omega
  obtain ⟨hmem, hval, huniq⟩ := logEpStar_spec g hgD hD
  obtain ⟨hmem', hval', huniq'⟩ := logEpStar_spec g hgD' hD'
  have hnn : ∀ {t : ℕ} {E : Type u} [CommRing E] [IsLocalRing E] {f : Fin t → E} {ε : Fin t → ℝ},
      ε ∈ logOmegaStar E f g → ∀ k, 0 ≤ ε k := by
    rintro t E _ _ f ε ⟨_, _, _, _, _, _, _, _, hε⟩ k
    exact hε.1 k
  have hpsi : ∀ ε ∈ logOmegaStar (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g,
      g.psi (logExtendByZero e y ε) = g.psi ε := fun ε hε =>
    logSpecial_psi_extend g y ε (hnn hε) hsN
  have hle : logInv2 D e g g ≤
      logInv2 (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g g := by
    refine le_iInf₂ fun ε hε => ?_
    rw [← hpsi ε hε]
    have hε' : logExtendByZero e y ε ∈ logOmegaStar D e g := by
      rw [hΩ] at hε; exact hε
    exact iInf₂_le _ hε'

  have hrestr : (∀ j, logEpStar D e g g j ≠ 0 → e j ∈ y) →
      (fun k => (logEpStar D e g g ((logSupportIn e y).orderEmbOfFin rfl k) : ℝ)) ∈
        logOmegaStar (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g ∧
      logExtendByZero e y
          (fun k => (logEpStar D e g g ((logSupportIn e y).orderEmbOfFin rfl k) : ℝ)) =
        fun j => (logEpStar D e g g j : ℝ) := fun hsupp => by
    have hext := logSpecial_extend_restrict (e := e) y (fun j => (logEpStar D e g g j : ℝ)) fun j hj => by
      by_contra hne
      have h1 : logEpStar D e g g j ≠ 0 := fun h0 => hne (by rw [h0, Rat.cast_zero])
      exact hj (by simpa [logSupportIn] using hsupp j h1)
    refine ⟨?_, hext⟩
    rw [hΩ]
    show logExtendByZero e y _ ∈ logOmegaStar D e g
    rw [hext]
    exact hmem
  have hiff : logInv2 (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g g =
      logInv2 D e g g ↔ ∀ j, logEpStar D e g g j ≠ 0 → e j ∈ y := by
    constructor
    · intro heq j hj
      have h1 : logExtendByZero e y
          (fun k => (logEpStar (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g g k : ℝ))
          ∈ logOmegaStar D e g := by
        rw [hΩ] at hmem'; exact hmem'
      have h2 := huniq _ h1 (by rw [hpsi _ hmem', hval', heq])
      have h3 : logExtendByZero e y
          (fun k => (logEpStar (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g g k : ℝ))
          j ≠ 0 := by
        rw [h2]
        show (logEpStar D e g g j : ℝ) ≠ 0
        exact_mod_cast hj
      by_contra hjy
      apply h3
      unfold logExtendByZero
      rw [dif_neg (by simp [logSupportIn, hjy])]
    · intro hsupp
      obtain ⟨hr, hext⟩ := hrestr hsupp
      refine le_antisymm ?_ hle
      calc logInv2 (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g g
          ≤ ENNReal.ofReal (g.psi
            (fun k => (logEpStar D e g g ((logSupportIn e y).orderEmbOfFin rfl k) : ℝ))) :=
            iInf₂_le _ hr
        _ = logInv2 D e g g := by rw [← hpsi _ hr, hext, hval]
  refine ⟨hle, hiff, fun hsupp k => ?_⟩
  obtain ⟨hr, hext⟩ := hrestr hsupp
  have h1 := huniq' _ hr (by rw [← hpsi _ hr, hext, hval, hiff.mpr hsupp])
  have h2 := congrFun h1 k
  exact_mod_cast h2.symm

theorem logSpecial_io [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y)
    (hy : ringKrullDim (D ⧸ y) = 1 ∨ (y = logPStar D e g g ∧
      logEpStar D e g g ≠ 0)) :
    logIoValue (logMu D e) (logVal D e g g) ≤
        logIoValue (logMu (logCompletion (Localization.AtPrime y)) (logSubFamily e y))
          (logVal (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g g) ∧
      (logIoValue (logMu (logCompletion (Localization.AtPrime y)) (logSubFamily e y))
          (logVal (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g g) =
        logIoValue (logMu D e) (logVal D e g g) ↔ logPStar D e g g ≤ y) ∧
      (logPStar D e g g ≤ y →
        (∀ r : ℝ, 0 < r → r ≤ 1 →
          logDIdeal (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g g r =
            (logDIdeal D e g g r).map (algebraMap D (logCompletion (Localization.AtPrime y)))) ∧
        logPStar (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g g =
          (logPStar D e g g).map (algebraMap D (logCompletion (Localization.AtPrime y))) ∧
        ∀ k, logEpStar (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g g k =
          logEpStar D e g g ((logSupportIn e y).orderEmbOfFin rfl k)) ∧
      (logMu (logCompletion (Localization.AtPrime y)) (logSubFamily e y) = logMu D e →
        logInv1 (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g = logInv1 D e g →
        ∀ ε : Fin (logSupportIn e y).card → ℝ,
          ε ∈ logOmegaStar (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g ↔
            (fun j => if h : j ∈ logSupportIn e y then
              ε (((logSupportIn e y).orderIsoOfFin rfl).symm ⟨j, h⟩) else 0) ∈
              logOmegaStar D e g) := by
  classical
  have hD' := logSpecial_isLogGerm hD y hJ
  have hgD : g.Good (ringChar (ResidueField D)) := hg _ hD.le_residueChar
  have hgD' : g.Good (ringChar (ResidueField (logCompletion (Localization.AtPrime y)))) :=
    hg _ hD'.le_residueChar
  obtain ⟨m, a, f, x, Y, u, w, hL, hopt⟩ := logOptimal_exists g hgD hD
  have hΩL : logOmegaStar D e g = logOmega (e := e) x Y w :=
    Set.Subset.antisymm (fun ε ⟨m', a', f', x', Y', u', w', hL', hε⟩ =>
      hopt m' a' f' x' Y' u' w' hL' hε) (fun ε hε => ⟨m, a, f, x, Y, u, w, hL, hε⟩)
  obtain ⟨hmem, -, -⟩ := logEpStar_spec g hgD hD
  have hεL : (fun j => (logEpStar D e g g j : ℝ)) ∈ logOmega (e := e) x Y w := hΩL ▸ hmem
  obtain ⟨hdD, hPD⟩ := logDIdeal_eq g hgD hD hL hεL
  have hnn : ∀ j, 0 ≤ logEpStar D e g g j := fun j => by
    have : (0 : ℝ) ≤ (logEpStar D e g g j : ℝ) := hεL.1 j
    exact_mod_cast this
  have hsuppP : logPStar D e g g ≤ y → ∀ j, logEpStar D e g g j ≠ 0 → e j ∈ y := fun hP j hj =>
    hP (by
      rw [hPD]
      exact Ideal.subset_span (Set.mem_union_right _ ⟨j, lt_of_le_of_ne (hnn j) (Ne.symm hj), rfl⟩))
  have hPle : (∀ i, x i ∈ y) → (∀ j, Y j ∈ y) → (∀ j, logEpStar D e g g j ≠ 0 → e j ∈ y) →
      logPStar D e g g ≤ y := fun hx hY hsupp => by
    rw [hPD, Ideal.span_le]
    rintro z ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩)
    · exact hx i
    · exact hY j
    · exact hsupp j (ne_of_gt hj)
  have hμle := logSpecialStep_mu_le g hg hD y hJ hy
  have hc1 := fun hμ => logSpecialStep_inv1_le g hg hD y hJ hy hμ
  have hcore := fun hμ hc => logSpecial_core g hg hD y hJ hy hμ hc hL hopt
  have hconv := fun hP => logSpecialStep_of_pStar_le g hg hD y hJ hy hP
  have hPagree : logPStar D e g g ≤ y →
      logMu (logCompletion (Localization.AtPrime y)) (logSubFamily e y) = logMu D e ∧
      logInv1 (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g = logInv1 D e g :=
    fun hP => ⟨(hconv hP).1, le_antisymm (hconv hP).2 (hc1 (hconv hP).1)⟩
  have hval : ∀ {t : ℕ} {E : Type u} [CommRing E] [IsLocalRing E] {f : Fin t → E},
      logVal E f g g = toLex (logInv1 E f g, logInv2 E f g g) := fun {_ _ _ _ _} => rfl
  rw [hval, hval]
  refine ⟨?_, ?_, fun hP => ?_, fun hμ hc ε => ?_⟩
  · rw [logSpecial_io_le_iff]
    rcases hμle.lt_or_eq with hlt | hμ
    · exact Or.inl hlt
    · right
      refine ⟨hμ.symm, ?_⟩
      rcases (hc1 hμ).lt_or_eq with hclt | hceq
      · exact Or.inl hclt
      · obtain ⟨-, -, -, -, -, -, hΩ⟩ := hcore hμ hceq.symm
        exact Or.inr ⟨hceq, (logSpecial_inv2 g hg hD y hJ hΩ).1⟩
  · rw [logSpecial_io_eq_iff]
    constructor
    · rintro ⟨hμ, hc, hi⟩
      obtain ⟨hx, hY, -, -, -, -, hΩ⟩ := hcore hμ hc
      exact hPle hx hY ((logSpecial_inv2 g hg hD y hJ hΩ).2.1.mp hi)
    · intro hP
      obtain ⟨hμ, hc⟩ := hPagree hP
      obtain ⟨-, -, -, -, -, -, hΩ⟩ := hcore hμ hc
      exact ⟨hμ, hc, (logSpecial_inv2 g hg hD y hJ hΩ).2.1.mpr (hsuppP hP)⟩
  · obtain ⟨hμ, hc⟩ := hPagree hP
    obtain ⟨hx, hY, f', u', hLy, hΩ'L, hΩ⟩ := hcore hμ hc
    have hsupp := hsuppP hP
    have hεk := (logSpecial_inv2 g hg hD y hJ hΩ).2.2 hsupp
    obtain ⟨hmem', -, -⟩ := logEpStar_spec g hgD' hD'
    have hεLy := hΩ'L ▸ hmem'
    obtain ⟨hdD', hPD'⟩ := logDIdeal_eq g hgD' hD' hLy hεLy
    have hεreal : (fun k => (logEpStar (logCompletion (Localization.AtPrime y)) (logSubFamily e y)
        g g k : ℝ)) = fun k => (logEpStar D e g g ((logSupportIn e y).orderEmbOfFin rfl k) : ℝ) :=
      funext fun k => by rw [hεk k]
    have hext := logSpecial_extend_restrict (e := e) y (fun j => (logEpStar D e g g j : ℝ))
      fun j hj => by
        by_contra hne
        have h1 : logEpStar D e g g j ≠ 0 := fun h0 => hne (by rw [h0, Rat.cast_zero])
        exact hj (by simpa [logSupportIn] using hsupp j h1)
    refine ⟨fun r hr hr1 => ?_, ?_, hεk⟩
    · rw [hdD' r hr hr1, hdD r hr hr1, logSpecial_filtration_map y x Y w, hεreal, hext]
    · rw [hPD', hPD, Ideal.map_span]
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_union, Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, hk, rfl⟩)
        · exact ⟨x i, Or.inl (Or.inl ⟨i, rfl⟩), rfl⟩
        · exact ⟨Y j, Or.inl (Or.inr ⟨j, rfl⟩), rfl⟩
        · refine ⟨e ((logSupportIn e y).orderEmbOfFin rfl k), Or.inr ⟨_, ?_, rfl⟩, rfl⟩
          rwa [hεk k] at hk
      · rintro ⟨z, ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩), rfl⟩
        · exact Or.inl (Or.inl ⟨i, rfl⟩)
        · exact Or.inl (Or.inr ⟨j, rfl⟩)
        · have hjJ : j ∈ logSupportIn e y := by
            simpa [logSupportIn] using hsupp j (ne_of_gt hj)
          set k := ((logSupportIn e y).orderIsoOfFin rfl).symm ⟨j, hjJ⟩ with hk
          have hkj : (logSupportIn e y).orderEmbOfFin rfl k = j := by
            rw [← Finset.coe_orderIsoOfFin_apply, hk, OrderIso.apply_symm_apply]
          refine Or.inr ⟨k, ?_, ?_⟩
          · rw [hεk k, hkj]; exact hj
          · show _ = algebraMap D _ (e ((logSupportIn e y).orderEmbOfFin rfl k))
            rw [hkj]
  · obtain ⟨-, -, -, -, -, -, hΩ⟩ := hcore hμ hc
    rw [hΩ]
    exact Iff.rfl

end Special

end LargeCharacteristic.Mixed

end

