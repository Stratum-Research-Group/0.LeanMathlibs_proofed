import Desingularization.MathlibCompat.RingHom
import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Mixed.LogGerm.Cone
import LargeCharacteristic.Mixed.LogGerm.Basic
import LargeCharacteristic.Mixed.LogGerm.StratumInv
import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.Invariant.Admissible
import LargeCharacteristic.LocalInvariant.RootIdeal
import LargeCharacteristic.Descent.LiftProjection
import LargeCharacteristic.Descent.VertexReesR
import LargeCharacteristic.Descent.VertexParts
import LargeCharacteristic.Descent.GenericInitialProof
import LargeCharacteristic.Foundations.FiniteAlgebraDVR
import LargeCharacteristic.Foundations.FiniteAlgebraRoots
import LargeCharacteristic.Foundations.PowerSeriesRing
import LargeCharacteristic.LocalInvariant.RingEquivTransport
import LargeCharacteristic.Invariant.Transport
import LargeCharacteristic.Invariant.Scaling
import LargeCharacteristic.Invariant.SepParamFinite

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

def coneStratumFamily {D : Type u} [CommRing D] {s : ℕ} (e : Fin s → D) (nE : Fin s → ℕ) :
    Fin s → D :=
  fun j => if 0 < nE j then e j else 0

abbrev ConeStratumFree (f : ℕ) {s : ℕ} (nE : Fin s → ℕ) : Type :=
  Fin f ⊕ {j : Fin s // nE j = 0}

def coneStratumWeight {a : ℕ} (τ : Type) (N : ℕ) (nY : Fin a → ℕ) : Fin a ⊕ τ → ℝ :=
  Sum.elim (fun j => (nY j : ℝ) / N) fun _ => 0

theorem coneStratumWeight_nonneg {a : ℕ} (τ : Type) (N : ℕ) (nY : Fin a → ℕ) :
    ∀ v, 0 ≤ coneStratumWeight τ N nY v := by
  rintro (j | t)
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

def coneStratumRestrict {A κ : Type*} [CommRing A] [Field κ] (a : ℕ) {τ ν : Type}
    (α : A ≃+* MvPowerSeries τ κ) :
    MvPolynomial (Fin a ⊕ ν) A →+* MvPowerSeries (Fin a ⊕ τ) κ :=
  MvPolynomial.eval₂Hom
    ((MvPowerSeries.rename (R := κ) (⇑(Function.Embedding.inr : τ ↪ Fin a ⊕ τ))).toRingHom.comp
      α.toRingHom)
    (Sum.elim (fun j => MvPowerSeries.X (Sum.inl j)) fun _ => 0)

section Curry

variable {σ τ R : Type*} [CommRing R]

abbrev coneStratumSplit (σ τ : Type*) : (σ ⊕ τ →₀ ℕ) ≃+ (σ →₀ ℕ) × (τ →₀ ℕ) :=
  Finsupp.sumFinsuppAddEquivProdFinsupp

def coneStratumCurryFun (F : MvPowerSeries σ (MvPowerSeries τ R)) : MvPowerSeries (σ ⊕ τ) R :=
  fun b => MvPowerSeries.coeff (coneStratumSplit σ τ b).2
    (MvPowerSeries.coeff (coneStratumSplit σ τ b).1 F)

def coneStratumUncurryFun (G : MvPowerSeries (σ ⊕ τ) R) : MvPowerSeries σ (MvPowerSeries τ R) :=
  fun p q => MvPowerSeries.coeff ((coneStratumSplit σ τ).symm (p, q)) G

theorem coneStratumCurryFun_coeff (F : MvPowerSeries σ (MvPowerSeries τ R)) (b : σ ⊕ τ →₀ ℕ) :
    MvPowerSeries.coeff b (coneStratumCurryFun F) = MvPowerSeries.coeff (coneStratumSplit σ τ b).2
      (MvPowerSeries.coeff (coneStratumSplit σ τ b).1 F) := rfl

theorem coneStratumCurryFun_mul (F G : MvPowerSeries σ (MvPowerSeries τ R)) :
    coneStratumCurryFun (F * G) = coneStratumCurryFun F * coneStratumCurryFun G := by
  ext b
  rw [coneStratumCurryFun_coeff, MvPowerSeries.coeff_mul, map_sum, MvPowerSeries.coeff_mul]
  simp only [MvPowerSeries.coeff_mul, coneStratumCurryFun_coeff]
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun c => ((coneStratumSplit σ τ).symm (c.1.1, c.2.1), (coneStratumSplit σ τ).symm (c.1.2, c.2.2)))
    (fun c => ⟨((coneStratumSplit σ τ c.1).1, (coneStratumSplit σ τ c.2).1),
      ((coneStratumSplit σ τ c.1).2, (coneStratumSplit σ τ c.2).2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    rw [← map_add, Prod.mk_add_mk, h.1, h.2]
    simp
  · rintro ⟨c1, c2⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    rw [← h, map_add]
    exact ⟨rfl, rfl⟩
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ _
    simp
  · rintro ⟨c1, c2⟩ _
    simp
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ _
    simp

theorem coneStratumCurryFun_add (F G : MvPowerSeries σ (MvPowerSeries τ R)) :
    coneStratumCurryFun (F + G) = coneStratumCurryFun F + coneStratumCurryFun G := by
  ext b
  simp only [map_add, coneStratumCurryFun_coeff]

def coneStratumCurryEquiv (σ τ R : Type*) [CommRing R] :
    MvPowerSeries σ (MvPowerSeries τ R) ≃+* MvPowerSeries (σ ⊕ τ) R where
  toFun := coneStratumCurryFun
  invFun := coneStratumUncurryFun
  left_inv F := by
    ext p q
    show MvPowerSeries.coeff _ (MvPowerSeries.coeff _ F) = _
    simp
  right_inv G := by
    ext b
    show MvPowerSeries.coeff _ G = _
    simp
  map_mul' := coneStratumCurryFun_mul
  map_add' := coneStratumCurryFun_add

theorem coneStratumCurryEquiv_X (j : σ) :
    coneStratumCurryEquiv σ τ R (MvPowerSeries.X j) = MvPowerSeries.X (Sum.inl j) := by
  ext b
  show MvPowerSeries.coeff _ (MvPowerSeries.coeff _ (MvPowerSeries.X j)) = _
  rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
  have hiff : b = Finsupp.single (Sum.inl j) 1 ↔
      (coneStratumSplit σ τ b).1 = Finsupp.single j 1 ∧ (coneStratumSplit σ τ b).2 = 0 := by
    constructor
    · rintro rfl
      refine ⟨?_, ?_⟩ <;> ext y <;> simp [Finsupp.single_apply]
    · rintro ⟨h1, h2⟩
      ext (y | y)
      · have := congrArg (fun g => g y) h1
        simpa [Finsupp.single_apply] using this
      · have := congrArg (fun g => g y) h2
        simpa [Finsupp.single_apply] using this
  by_cases h1 : (coneStratumSplit σ τ b).1 = Finsupp.single j 1
  · rw [if_pos h1, MvPowerSeries.coeff_one]
    by_cases h2 : (coneStratumSplit σ τ b).2 = 0
    · rw [if_pos h2, if_pos (hiff.2 ⟨h1, h2⟩)]
    · rw [if_neg h2, if_neg fun h => h2 (hiff.1 h).2]
  · rw [if_neg h1, map_zero, if_neg fun h => h1 (hiff.1 h).1]

theorem coneStratumCurryEquiv_C (r : MvPowerSeries τ R) :
    coneStratumCurryEquiv σ τ R (MvPowerSeries.C r) =
      MvPowerSeries.rename (R := R) (⇑(Function.Embedding.inr : τ ↪ σ ⊕ τ)) r := by
  ext b
  show MvPowerSeries.coeff _ (MvPowerSeries.coeff _ (MvPowerSeries.C r)) = _
  rw [MvPowerSeries.coeff_C]
  by_cases h1 : (coneStratumSplit σ τ b).1 = 0
  · rw [if_pos h1]
    have hb : b = Finsupp.embDomain (Function.Embedding.inr : τ ↪ σ ⊕ τ)
        (coneStratumSplit σ τ b).2 := by
      ext (y | y)
      · have := congrArg (fun g => g y) h1
        simp only [Finsupp.coe_zero, Pi.zero_apply] at this
        rw [Finsupp.embDomain_of_notMem_range _ _ _ (by simp)]
        simpa using this
      · rw [show (Sum.inr y : σ ⊕ τ) = (Function.Embedding.inr : τ ↪ σ ⊕ τ) y from rfl,
          Finsupp.embDomain_apply]
        simp
    conv_rhs => rw [hb]
    rw [MvPowerSeries.coeff_embDomain_rename]
  · rw [if_neg h1, map_zero, MvPowerSeries.coeff_rename_eq_zero]
    rintro ⟨c, hc⟩
    apply h1
    ext y
    have := congrArg (fun g => g (Sum.inl y)) hc
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at this
    simp [← this]

def coneStratumSeriesEquiv {A κ : Type*} [CommRing A] [Field κ] (a : ℕ) {τ : Type}
    (α : A ≃+* MvPowerSeries τ κ) : MvPowerSeries (Fin a) A ≃+* MvPowerSeries (Fin a ⊕ τ) κ :=
  (RingEquiv.ofRingHom (MvPowerSeries.map α.toRingHom) (MvPowerSeries.map α.symm.toRingHom)
      (RingHom.ext fun F => MvPowerSeries.ext fun b => by simp)
      (RingHom.ext fun F => MvPowerSeries.ext fun b => by simp)).trans
    (coneStratumCurryEquiv (Fin a) τ κ)

theorem coneStratumSeriesEquiv_X {A κ : Type*} [CommRing A] [Field κ] (a : ℕ) {τ : Type}
    (α : A ≃+* MvPowerSeries τ κ) (j : Fin a) :
    coneStratumSeriesEquiv a α (MvPowerSeries.X j) = MvPowerSeries.X (Sum.inl j) := by
  show coneStratumCurryEquiv (Fin a) τ κ (MvPowerSeries.map α.toRingHom (MvPowerSeries.X j)) = _
  rw [MvPowerSeries.map_X, coneStratumCurryEquiv_X]

theorem coneStratumSeriesEquiv_C {A κ : Type*} [CommRing A] [Field κ] (a : ℕ) {τ : Type}
    (α : A ≃+* MvPowerSeries τ κ) (r : A) :
    coneStratumSeriesEquiv a α (MvPowerSeries.C r) =
      MvPowerSeries.rename (R := κ) (⇑(Function.Embedding.inr : τ ↪ Fin a ⊕ τ)) (α r) := by
  show coneStratumCurryEquiv (Fin a) τ κ (MvPowerSeries.map α.toRingHom (MvPowerSeries.C r)) = _
  rw [MvPowerSeries.map_C, coneStratumCurryEquiv_C]
  rfl

end Curry

theorem coneStratumSeriesEquiv_comp_logConeRestrict {D : Type*} [CommRing D] {s m a : ℕ}
    (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)
    {κ : Type*} [Field κ] {τ : Type} (α : logConeBase x Y e N nY nE ≃+* MvPowerSeries τ κ) :
    (coneStratumSeriesEquiv a α).toRingHom.comp (logConeRestrict x Y e N nY nE) =
      coneStratumRestrict a α := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      coneStratumRestrict, MvPolynomial.eval₂Hom_C]
    rw [show logConeRestrict x Y e N nY nE (MvPolynomial.C r) = MvPowerSeries.C r from
      MvPolynomial.aeval_C _ r, coneStratumSeriesEquiv_C]
    rfl
  · rcases v with j | j
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        coneStratumRestrict, MvPolynomial.eval₂Hom_X', Sum.elim_inl]
      rw [show logConeRestrict x Y e N nY nE (MvPolynomial.X (Sum.inl j)) = MvPowerSeries.X j from
        MvPolynomial.aeval_X _ _, coneStratumSeriesEquiv_X]
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        coneStratumRestrict, MvPolynomial.eval₂Hom_X', Sum.elim_inr]
      rw [show logConeRestrict x Y e N nY nE (MvPolynomial.X (Sum.inr j)) = 0 from
        MvPolynomial.aeval_X _ _, map_zero]

theorem coneStratum_admissible_of_roots {σ κ ι : Type*} [Fintype σ] [Field κ]
    {P Q : MonicSystem (MvPowerSeries σ κ) ι}
    (h : ∀ i, ∀ θ ∈ ((P.f i).map (algebraMap (MvPowerSeries σ κ)
        (AlgebraicClosure (FractionRing (MvPowerSeries σ κ))))).roots,
      ((Q.f i).map (algebraMap (MvPowerSeries σ κ)
        (AlgebraicClosure (FractionRing (MvPowerSeries σ κ))))).IsRoot θ)
    {c : ι → MvPowerSeries σ κ} {C : Centre σ κ} (hQ : Q.Admissible c C) : P.Admissible c C := by
  have hν : ∀ (g : MvPowerSeries σ κ) (a : ℝ), 0 ≤ a → (g ∈ C.ideal a ↔ (a : WithTop ℝ) ≤
      LocalInvariant.rootIdealValuation C (algebraMap (MvPowerSeries σ κ)
        (AlgebraicClosure (FractionRing (MvPowerSeries σ κ))) g)) :=
    fun g a _ => (LocalInvariant.rootIdealValuation_algebraMap C g a).symm
  rw [P.admissible_iff_roots c C hQ.1 _ hν]
  have hQ' := (Q.admissible_iff_roots c C hQ.1 _ hν).1 hQ
  intro i θ hθ
  refine hQ' i θ ?_
  rw [Polynomial.mem_roots ((Q.monic i).map _).ne_zero]
  exact h i θ hθ

section ConeStratumSteps

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

theorem coneStratum_nontrivial (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    Nontrivial (logStratum D (coneStratumFamily e nE)) := by
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  rw [Ne, Ideal.radical_eq_top, Ideal.eq_top_iff_one]
  intro h1
  have hle : Ideal.span (Set.range (coneStratumFamily e nE)) ≤ maximalIdeal D := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    unfold coneStratumFamily
    split_ifs
    · exact hS.germ.mem_maximalIdeal j
    · exact zero_mem _
  exact (maximalIdeal.isMaximal D).ne_top ((Ideal.eq_top_iff_one _).2 (hle h1))

theorem coneStratum_ringChar (_hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [Nontrivial (logStratum D (coneStratumFamily e nE))] :
    ringChar (ResidueField (logStratum D (coneStratumFamily e nE))) =
      ringChar (ResidueField D) := by
  have hloc : IsLocalHom (logStratumMk D (coneStratumFamily e nE)) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  let ψ : ResidueField D →+* ResidueField (logStratum D (coneStratumFamily e nE)) :=
    ResidueField.map (logStratumMk D (coneStratumFamily e nE))
  have hinj : Function.Injective ψ := ψ.injective
  have := ringChar.charP (ResidueField D)
  have := charP_of_injective_ringHom hinj (ringChar (ResidueField D))
  exact ringChar.eq _ _

private theorem coneStratum_append_weights {a s : ℕ} (nY : Fin a → ℕ) (nE : Fin s → ℕ) :
    (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) =
      fun i => ((Fin.append nY nE i : ℕ) : ℝ) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i <;> simp

private theorem coneStratum_map_monomial {D : Type*} [CommRing D] {s a : ℕ} (e : Fin s → D)
    (nE : Fin s → ℕ) (Y : Fin a → D) (nY : Fin a → ℕ) (d : ℕ) :
    (valuativeMonomialIdeal (Fin.append Y e) (Fin.append nY nE) d).map
        (Ideal.Quotient.mk (Ideal.span (Set.range (coneStratumFamily e nE))).radical) ≤
      valuativeMonomialIdeal
        (fun j => Ideal.Quotient.mk (Ideal.span (Set.range (coneStratumFamily e nE))).radical (Y j))
        nY d := by
  classical
  rw [valuativeMonomialIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨g, ⟨β, hβ, rfl⟩, rfl⟩
  rw [Fin.prod_univ_add, map_mul, map_prod, map_prod]
  simp only [Fin.append_left, Fin.append_right, map_pow]
  by_cases hk : ∃ k, 0 < nE k ∧ 0 < β (Fin.natAdd a k)
  · obtain ⟨k, hk1, hk2⟩ := hk
    have h0 : Ideal.Quotient.mk (Ideal.span (Set.range (coneStratumFamily e nE))).radical
        (e k) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      refine Ideal.le_radical (Ideal.subset_span ⟨k, ?_⟩)
      simp [coneStratumFamily, hk1]
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [h0, zero_pow hk2.ne']), mul_zero]
    exact zero_mem _
  · push Not at hk
    have hsum : d ≤ ∑ j, nY j * β (Fin.castAdd s j) := by
      rw [Fin.sum_univ_add] at hβ
      simp only [Fin.append_left, Fin.append_right] at hβ
      have h0 : ∑ k, nE k * β (Fin.natAdd a k) = 0 := Finset.sum_eq_zero fun k _ => by
        rcases Nat.eq_zero_or_pos (nE k) with h | h
        · simp [h]
        · simp [Nat.le_zero.mp (hk k h)]
      omega
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨fun j => β (Fin.castAdd s j), hsum, rfl⟩)

theorem coneStratum_x_mem_level (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [Nontrivial (logStratum D (coneStratumFamily e nE))] (i : Fin m) :
    logStratumMk D (coneStratumFamily e nE) (x i) ∈
      valuativeLevel (fun j => logStratumMk D (coneStratumFamily e nE) (Y j))
        (fun j => (nY j : ℝ) / N) 1 := by
  have hD := hS.germ
  have := hD.isNoetherianRing
  have := hD.isReduced
  have h1 := hS.mem i
  rw [coneStratum_append_weights] at h1
  obtain ⟨k, c, hk, hc, heq⟩ := (valuativeLevel_iff_equation _ _ N _).1 h1
  have : IsReduced (logStratum D (coneStratumFamily e nE)) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  have : IsNoetherianRing (logStratum D (coneStratumFamily e nE)) :=
    Ideal.Quotient.isNoetherianRing _
  have h2 : logStratumMk D (coneStratumFamily e nE) (x i) ∈
      valuativeLevel (fun j => logStratumMk D (coneStratumFamily e nE) (Y j))
        (fun j => (nY j : ℝ)) N := by
    rw [valuativeLevel_iff_equation]
    refine ⟨k, fun l => logStratumMk D (coneStratumFamily e nE) (c l), hk,
      fun l => coneStratum_map_monomial e nE Y nY _ (Ideal.mem_map_of_mem _ (hc l)), ?_⟩
    have h3 := congrArg (logStratumMk D (coneStratumFamily e nE)) heq
    simpa only [map_add, map_pow, map_sum, map_mul, map_zero] using h3
  have hN : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
  have hw : (fun j => (nY j : ℝ) / N) = (1 / (N : ℝ)) • fun j => (nY j : ℝ) := by
    funext j
    simp [div_eq_inv_mul]
  rw [hw, valuativeLevel_smul_weights _ _ _ (by positivity), one_div_one_div]
  exact h2

private def coneStratumSub {D : Type*} {s : ℕ} (e : Fin s → D) (nE : Fin s → ℕ) :
    Fin (Finset.univ.filter fun j => 0 < nE j).card → D :=
  fun i => e ((Finset.univ.filter fun j => 0 < nE j).equivFin.symm i)

private theorem coneStratumSub_span {D : Type*} [CommRing D] {s : ℕ} (e : Fin s → D)
    (nE : Fin s → ℕ) :
    Ideal.span (Set.range (coneStratumSub e nE)) =
      Ideal.span (Set.range (coneStratumFamily e nE)) := by
  classical
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hj := (Finset.mem_filter.mp
      ((Finset.univ.filter fun j => 0 < nE j).equivFin.symm i).2).2
    exact Ideal.subset_span ⟨((Finset.univ.filter fun j => 0 < nE j).equivFin.symm i : Fin s),
      by simp [coneStratumFamily, coneStratumSub, hj]⟩
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : 0 < nE j
    · have hjm : j ∈ Finset.univ.filter fun j => 0 < nE j := by simp [hj]
      refine Ideal.subset_span ⟨(Finset.univ.filter fun j => 0 < nE j).equivFin ⟨j, hjm⟩, ?_⟩
      simp [coneStratumFamily, coneStratumSub, hj]
    · simp only [coneStratumFamily, if_neg hj]
      exact zero_mem _

private theorem coneStratum_dim_nat {x : WithBot ℕ∞} {n : ℕ} (h0 : 0 ≤ x) (hn : x ≤ n) :
    ∃ d : ℕ, x = d := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe y =>
    induction y using ENat.recTopCoe with
    | top =>
      exfalso
      have h1 : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞) := hn
      rw [WithBot.coe_le_coe, top_le_iff] at h1
      exact ENat.coe_ne_top n h1
    | coe d => exact ⟨d, rfl⟩

private theorem coneStratumSub_isLogGerm {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {p₀ N₀ m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
    {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    IsLogGerm D (coneStratumSub e nE) p₀ N₀ := by
  classical
  have hD := hS.germ
  have := hD.isNoetherianRing
  refine ⟨hD.isNoetherianRing, hD.isAdicComplete, hD.isReduced, hD.infinite_residueField,
    hD.equidimensional, hD.prime_residueChar, hD.le_residueChar, ?_,
    fun i => hD.mem_maximalIdeal _, ?_⟩
  · rcases hD.vertical with h0 | ⟨-, hv⟩
    · exact Or.inl h0
    · rcases hS.allowed with ⟨j, hj⟩ | h0
      · exact Or.inr ⟨Finset.card_pos.mpr ⟨j, by simp [hj]⟩, fun i => hv _⟩
      · exact Or.inl h0
  · set J := Finset.univ.filter fun j => 0 < nE j with hJ
    set K := Finset.univ.filter fun j => ¬ 0 < nE j with hK
    have hJK : J.card + K.card = s := by
      rw [hJ, hK, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    obtain ⟨n, -, hn, -⟩ := hD.equidimensional
    have hq := hD.dim_quotient
    set I' := Ideal.span (Set.range (coneStratumSub e nE)) with hI'
    set I := Ideal.span (Set.range e) with hI
    have hjac : ∀ z ∈ maximalIdeal D, z ∈ Ring.jacobson D := fun z hz => by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact hz
    have hI'm : I' ≤ maximalIdeal D := by
      rw [hI', Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hD.mem_maximalIdeal _
    have hIm : I ≤ maximalIdeal D := by
      rw [hI, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hD.mem_maximalIdeal _
    have : Nontrivial (D ⧸ I') :=
      Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top hI'm)
    have : Nontrivial (D ⧸ I) :=
      Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top hIm)
    have : IsLocalRing (D ⧸ I') := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective

    have hL : ringKrullDim D ≤ ringKrullDim (D ⧸ I') + J.card := by
      have h1 := ringKrullDim_le_ringKrullDim_quotient_add_card
        (Finset.univ.image (coneStratumSub e nE)) (by
          intro z hz
          simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hz
          obtain ⟨i, rfl⟩ := hz
          exact hjac _ (hD.mem_maximalIdeal _))
      have h2 : Ideal.span ((Finset.univ.image (coneStratumSub e nE) : Finset D) : Set D) = I' := by
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      rw [h2] at h1
      refine h1.trans (add_le_add le_rfl ?_)
      have h3 := Finset.card_image_le (s := Finset.univ) (f := coneStratumSub e nE)
      rw [Finset.card_univ, Fintype.card_fin] at h3
      exact_mod_cast h3

    have hU : ringKrullDim (D ⧸ I') ≤ ringKrullDim (D ⧸ I) + K.card := by
      have h1 := ringKrullDim_le_ringKrullDim_quotient_add_card
        (K.image fun j => Ideal.Quotient.mk I' (e j)) (by
          intro z hz
          simp only [Finset.coe_image] at hz
          obtain ⟨j, -, rfl⟩ := hz
          rw [IsLocalRing.ringJacobson_eq_maximalIdeal,
            ← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
          exact Ideal.mem_map_of_mem _ (hD.mem_maximalIdeal j))
      have h2 : Ideal.span (((K.image fun j => Ideal.Quotient.mk I' (e j)) : Finset (D ⧸ I')) :
          Set (D ⧸ I')) = (Ideal.span (e '' (K : Set (Fin s)))).map (Ideal.Quotient.mk I') := by
        rw [Ideal.map_span, Finset.coe_image, Set.image_image]
      have h3 : I' ⊔ Ideal.span (e '' (K : Set (Fin s))) = I := by
        rw [hI', ← Ideal.span_union, hI]
        congr 1
        ext z
        simp only [Set.mem_union, Set.mem_range, Set.mem_image, coneStratumSub]
        constructor
        · rintro (⟨i, rfl⟩ | ⟨j, -, rfl⟩)
          · exact ⟨_, rfl⟩
          · exact ⟨j, rfl⟩
        · rintro ⟨j, rfl⟩
          by_cases hj : 0 < nE j
          · refine Or.inl ⟨(Finset.univ.filter fun j => 0 < nE j).equivFin ⟨j, by simp [hj]⟩, ?_⟩
            simp
          · refine Or.inr ⟨j, ?_, rfl⟩
            rw [hK]
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      rw [h2] at h1
      have h4 := ringKrullDim_eq_of_ringEquiv
        ((DoubleQuot.quotQuotEquivQuotSup I' (Ideal.span (e '' (K : Set (Fin s))))).trans
          (Ideal.quotEquivOfEq h3))
      rw [h4] at h1
      refine h1.trans (add_le_add le_rfl ?_)
      have h5 := Finset.card_image_le (s := K) (f := fun j => Ideal.Quotient.mk I' (e j))
      exact_mod_cast h5
    have hle' : ringKrullDim (D ⧸ I') ≤ n := by
      rw [← hn]; exact ringKrullDim_quotient_le I'
    have hle : ringKrullDim (D ⧸ I) ≤ n := by
      rw [← hn]; exact ringKrullDim_quotient_le I
    obtain ⟨d', hd'⟩ := coneStratum_dim_nat (ringKrullDim_nonneg_of_nontrivial) hle'
    obtain ⟨d, hd⟩ := coneStratum_dim_nat (ringKrullDim_nonneg_of_nontrivial) hle
    rw [hd', hn] at hL ⊢
    rw [hd', hd] at hU
    rw [hd, hn] at hq
    have e1 : d + s = n := by exact_mod_cast hq
    have e2 : n ≤ d' + J.card := by exact_mod_cast hL
    have e3 : d' ≤ d + K.card := by exact_mod_cast hU
    have e4 : d' + J.card = n := by omega
    exact_mod_cast e4

private theorem coneStratum_projection_gen {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {p₀ N₀ m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
    {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) (hw1 : ∀ j, nY j ≤ N)
    (I : Ideal D) (hI : I = Ideal.span (Set.range (coneStratumSub e nE)))
    [Nontrivial (D ⧸ I.radical)] [IsLocalRing (D ⧸ I.radical)]
    (hx : ∀ i, Ideal.Quotient.mk I.radical (x i) ∈
      valuativeLevel (fun j => Ideal.Quotient.mk I.radical (Y j)) (fun j => (nY j : ℝ) / N) 1) :
    ∃ φ : MvPowerSeries (Fin a ⊕ ConeStratumFree f nE) (ResidueField (D ⧸ I.radical)) →+*
        D ⧸ I.radical,
      IsReductionProjection (D ⧸ I.radical) φ ∧
      IsTorsionFreeVia (D ⧸ I.radical) φ ∧
      (∀ j, φ (MvPowerSeries.X (Sum.inl j)) = Ideal.Quotient.mk I.radical (Y j)) ∧
      (∀ k, φ (MvPowerSeries.X (Sum.inr (Sum.inl k))) = Ideal.Quotient.mk I.radical (u k)) ∧
      (∀ j : {j : Fin s // nE j = 0}, φ (MvPowerSeries.X (Sum.inr (Sum.inr j))) =
        Ideal.Quotient.mk I.radical (e j.1)) ∧
      Function.Surjective (MvPolynomial.eval₂Hom φ fun i => Ideal.Quotient.mk I.radical (x i)) ∧
      ∃ α : logConeBase x Y e N nY nE ≃+* MvPowerSeries (ConeStratumFree f nE)
          (ResidueField (D ⧸ I.radical)),
        ∀ d : D, φ (MvPowerSeries.rename (⇑(Function.Embedding.inr :
            ConeStratumFree f nE ↪ Fin a ⊕ ConeStratumFree f nE))
              (α (Ideal.Quotient.mk _ d))) - Ideal.Quotient.mk I.radical d ∈
          Ideal.span (Set.range (fun i => Ideal.Quotient.mk I.radical (x i)) ∪
            Set.range (fun j => Ideal.Quotient.mk I.radical (Y j))) := by
  classical
  subst hI
  have hG := coneStratumSub_isLogGerm hS
  have hD := hS.germ
  have := hD.isNoetherianRing
  set c := Fintype.card {j : Fin s // nE j = 0} with hc
  let offEq : {j : Fin s // nE j = 0} ≃ Fin c := Fintype.equivFin _
  let eOff : Fin c → D := fun i => e (offEq.symm i).1
  let w : Fin a → ℚ := fun j => (nY j : ℚ) / N
  have hN : (0 : ℚ) < N := by exact_mod_cast hS.N_pos
  have hw : ∀ j, 0 < w j ∧ w j ≤ 1 := fun j =>
    ⟨div_pos (by exact_mod_cast hS.nY_pos j) hN, (div_le_one hN).mpr (by exact_mod_cast hw1 j)⟩
  have hx' : ∀ i, logStratumMk D (coneStratumSub e nE) (x i) ∈
      valuativeLevel (fun j => logStratumMk D (coneStratumSub e nE) (Y j))
        (fun j => (w j : ℝ)) 1 := by
    intro i
    have h1 := hx i
    have h2 : (fun j => (w j : ℝ)) = fun j => (nY j : ℝ) / N := by
      funext j
      simp [w]
    rw [h2]
    exact h1
  have hrange_e : Set.range e = Set.range (coneStratumSub e nE) ∪ Set.range eOff := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : 0 < nE j
      · refine Or.inl ⟨(Finset.univ.filter fun j => 0 < nE j).equivFin ⟨j, by simp [hj]⟩, ?_⟩
        simp [coneStratumSub]
      · refine Or.inr ⟨offEq ⟨j, by omega⟩, ?_⟩
        simp [eOff]
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  have hrange_u : Set.range (Fin.append u eOff) = Set.range u ∪ Set.range eOff := by
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      induction k using Fin.addCases with
      | left k => exact Or.inl ⟨k, by simp⟩
      | right k => exact Or.inr ⟨k, by simp⟩
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨Fin.castAdd c k, by simp⟩
      · exact ⟨Fin.natAdd f k, by simp⟩
  have hgen : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range (Fin.append u eOff) ∪
      Set.range (coneStratumSub e nE)) = maximalIdeal D := by
    rw [← hS.preLift.1, hrange_u, hrange_e]
    congr 1
    ext z
    simp only [Set.mem_union]
    tauto
  have hJc : (Finset.univ.filter fun j => 0 < nE j).card + c = s := by
    rw [hc, Fintype.card_subtype]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s)))
      (p := fun j => 0 < nE j)
    rw [Finset.card_univ, Fintype.card_fin] at this
    have h2 : (Finset.univ.filter fun j => ¬ 0 < nE j) = Finset.univ.filter fun j => nE j = 0 :=
      Finset.filter_congr fun j _ => by omega
    rw [h2] at this
    exact this
  have hdim : ringKrullDim D = ((a + (f + c) + (Finset.univ.filter fun j => 0 < nE j).card : ℕ) :
      WithBot ℕ∞) := by
    rw [hS.preLift.2.1, show a + f + s = a + (f + c) + (Finset.univ.filter fun j => 0 < nE j).card by
      omega]
  obtain ⟨hnt, hDD⟩ := logStratum_isClassDD hG
  obtain ⟨ι, Φ, F, hι, hΦC, hΦX, hΦ, hsurj, hF, hadm⟩ :=
    logStratumInv_exists_data hG hgen hdim hw hx'
  have hRP := logStratumInv_isReductionProjection hG hDD hw hx' hΦ hΦX hsurj
  have htf := LocalInvariant.admissibleFacts_isTorsionFreeVia hDD hΦ

  let ρ : Fin a ⊕ ConeStratumFree f nE ≃ Fin (a + (f + c)) :=
    (Equiv.sumCongr (Equiv.refl (Fin a))
      ((Equiv.sumCongr (Equiv.refl (Fin f)) offEq).trans finSumFinEquiv)).trans finSumFinEquiv
  let R : MvPowerSeries (Fin a ⊕ ConeStratumFree f nE) (ResidueField (logStratum D (coneStratumSub e nE))) ≃+*
      MvPowerSeries (Fin (a + (f + c))) (ResidueField (logStratum D (coneStratumSub e nE))) :=
    (MvPowerSeries.renameEquiv _ ρ).toRingEquiv
  have hRC : ∀ c', R (MvPowerSeries.C c') = MvPowerSeries.C c' := fun c' => by
    simp [R]
  have hRX : ∀ v, R (MvPowerSeries.X v) = MvPowerSeries.X (ρ v) := fun v => by
    simp [R]
  let φ := Φ.comp R.toRingHom
  have hφX : ∀ v, φ (MvPowerSeries.X v) = Fin.append
      (fun j => logStratumMk D (coneStratumSub e nE) (Y j))
      (fun i => logStratumMk D (coneStratumSub e nE) (Fin.append u eOff i)) (ρ v) := fun v => by
    show Φ (R (MvPowerSeries.X v)) = _
    rw [hRX, hΦX]
  have hφproj : IsProjection _ φ := LocalInvariant.admissibleFacts_isProjection_comp hΦ R hRC
  refine ⟨φ, ⟨hφproj, ?_⟩, ?_, fun j => ?_, fun k => ?_, fun j => ?_, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hRP.exists_reduction
    refine ⟨M, ?_⟩
    rw [hM]
    congr 1
    unfold projectionIdeal
    congr 1
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨ρ.symm k, ?_⟩
      show Φ (R (MvPowerSeries.X (ρ.symm k))) = _
      rw [hRX, Equiv.apply_symm_apply]
    · rintro ⟨v, rfl⟩
      exact ⟨ρ v, by show _ = Φ (R _); rw [hRX]⟩
  · intro v d hvd
    rcases htf (R v) d hvd with h | h
    · left
      exact R.injective (by rw [h, map_zero])
    · exact Or.inr h
  · rw [hφX]
    simp [ρ]
  · rw [hφX]
    simp [ρ]
  · rw [hφX]
    simp [ρ, eOff]
  · intro t
    obtain ⟨p, hp⟩ := hsurj t
    refine ⟨MvPolynomial.map R.symm.toRingHom p, ?_⟩
    have hcomp : φ.comp R.symm.toRingHom = Φ := RingHom.ext fun r => by
      show Φ (R (R.symm r)) = Φ r
      rw [RingEquiv.apply_symm_apply]
    rw [← hp, MvPolynomial.eval₂Hom_map_hom, hcomp]
  ·
    have hker : RingHom.ker (algebraMap D (logGr x Y e N nY nE)) = _ := logConeKer_eq hS
    obtain ⟨hPprime', -⟩ := logConeBase_equiv hS
    have hPprime : (RingHom.ker (algebraMap D (logGr x Y e N nY nE))).IsPrime := hPprime'
    obtain ⟨-, -, hdimA⟩ := logConeNc_data_centre hS
    have hPtop : RingHom.ker (algebraMap D (logGr x Y e N nY nE)) ≠ ⊤ := hPprime.ne_top
    have hrad : (Ideal.span (Set.range (coneStratumSub e nE))).radical ≤
        RingHom.ker (algebraMap D (logGr x Y e N nY nE)) := by
      refine (Ideal.IsPrime.radical_le_iff hPprime).mpr ?_
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hj := (Finset.mem_filter.mp
        ((Finset.univ.filter fun j => 0 < nE j).equivFin.symm i).2).2
      rw [SetLike.mem_coe, hker]
      exact Ideal.subset_span (Or.inr ⟨_, hj, rfl⟩)
    let π : logStratum D (coneStratumSub e nE) →+* logConeBase x Y e N nY nE :=
      Ideal.Quotient.factor hrad
    have hπs : Function.Surjective π := Ideal.Quotient.factor_surjective hrad
    have : Nontrivial (logConeBase x Y e N nY nE) := Ideal.Quotient.nontrivial_iff.mpr hPtop
    have : IsLocalRing (logConeBase x Y e N nY nE) :=
      IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
    have : IsNoetherianRing (logConeBase x Y e N nY nE) := Ideal.Quotient.isNoetherianRing _
    have := hD.isAdicComplete
    have : IsAdicComplete (maximalIdeal (logConeBase x Y e N nY nE))
        (logConeBase x Y e N nY nE) := sepFinite_quotient_isAdicComplete _ hPtop
    have hπmax : (maximalIdeal (logStratum D (coneStratumSub e nE))).map π =
        maximalIdeal (logConeBase x Y e N nY nE) := map_maximalIdeal_of_surjective π hπs
    have : IsLocalHom π := ⟨fun z hz => by
      by_contra hz'
      have h1 : π z ∈ maximalIdeal (logConeBase x Y e N nY nE) := by
        rw [← hπmax]
        exact Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).mpr hz')
      exact (mem_maximalIdeal _).mp h1 hz⟩
    let ε : ResidueField (logStratum D (coneStratumSub e nE)) ≃+*
        ResidueField (logConeBase x Y e N nY nE) :=
      RingEquiv.ofBijective (ResidueField.map π) ⟨(ResidueField.map π).injective, fun z => by
        obtain ⟨z0, rfl⟩ := residue_surjective z
        obtain ⟨z1, rfl⟩ := hπs z0
        exact ⟨residue _ z1, ResidueField.map_residue π z1⟩⟩
    have hε : ∀ z, ε (residue _ z) = residue _ (π z) := fun z => ResidueField.map_residue π z
    let ρ' : ConeStratumFree f nE ≃ Fin (f + c) :=
      (Equiv.sumCongr (Equiv.refl (Fin f)) offEq).trans finSumFinEquiv
    let Mε : MvPowerSeries (Fin (f + c)) (ResidueField (logConeBase x Y e N nY nE)) →+*
        MvPowerSeries (Fin (f + c)) (ResidueField (logStratum D (coneStratumSub e nE))) :=
      MvPowerSeries.map ε.symm.toRingHom
    let Mε' : MvPowerSeries (Fin (f + c)) (ResidueField (logStratum D (coneStratumSub e nE))) →+*
        MvPowerSeries (Fin (f + c)) (ResidueField (logConeBase x Y e N nY nE)) :=
      MvPowerSeries.map ε.toRingHom
    have hMM : ∀ z, Mε (Mε' z) = z := fun z => by
      ext b
      simp [Mε, Mε']
    have hMM' : ∀ z, Mε' (Mε z) = z := fun z => by
      ext b
      simp [Mε, Mε']
    let ren := (MvPowerSeries.renameEquiv (ResidueField (logStratum D (coneStratumSub e nE)))
      ρ'.symm)
    let inrR := (MvPowerSeries.rename (R := ResidueField (logStratum D (coneStratumSub e nE)))
      (⇑(Function.Embedding.inr : ConeStratumFree f nE ↪ Fin a ⊕ ConeStratumFree f nE)))
    let β0 : MvPowerSeries (ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumSub e nE))) →+* logConeBase x Y e N nY nE :=
      π.comp (φ.comp inrR.toRingHom)
    let ΦA := β0.comp (ren.toRingEquiv.toRingHom.comp Mε)
    let ιA : ResidueField (logConeBase x Y e N nY nE) →+* logConeBase x Y e N nY nE :=
      π.comp (ι.comp ε.symm.toRingHom)
    have hιA : ∀ c', residue _ (ιA c') = c' := fun c' => by
      show residue _ (π (ι (ε.symm c'))) = c'
      rw [← hε, hι, RingEquiv.apply_symm_apply]
    have hP0 : ∀ z ∈ Set.range x ∪ Set.range Y ∪ Set.range (coneStratumSub e nE),
        z ∈ RingHom.ker (algebraMap D (logGr x Y e N nY nE)) := by
      rintro z ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩)
      · rw [hker]; exact Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩))
      · rw [hker]; exact Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
      · exact hrad (Ideal.le_radical (Ideal.subset_span ⟨i, rfl⟩))
    have hΦAC : ΦA.comp MvPowerSeries.C = ιA := by
      refine RingHom.ext fun c' => ?_
      show π (φ (inrR (ren (Mε (MvPowerSeries.C c'))))) = π (ι (ε.symm c'))
      have h1 : Mε (MvPowerSeries.C c') = MvPowerSeries.C (ε.symm c') := by
        simp [Mε]
      have h2 : ren (MvPowerSeries.C (ε.symm c')) = MvPowerSeries.C (ε.symm c') := by
        simp [ren]
      have h3 : inrR (MvPowerSeries.C (ε.symm c')) = MvPowerSeries.C (ε.symm c') := by
        simp [inrR]
      rw [h1, h2, h3]
      show π (Φ (R (MvPowerSeries.C (ε.symm c')))) = _
      rw [hRC, ← hΦC]
      rfl
    have ht : ∀ i, ΦA (MvPowerSeries.X i) =
        Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))) (Fin.append u eOff i) := by
      intro i
      show π (φ (inrR (ren (Mε (MvPowerSeries.X i))))) = _
      have h1 : Mε (MvPowerSeries.X i) = MvPowerSeries.X i := by simp [Mε]
      have h2 : ren (MvPowerSeries.X i) = MvPowerSeries.X (ρ'.symm i) := by simp [ren]
      have h3 : inrR (MvPowerSeries.X (ρ'.symm i)) = MvPowerSeries.X (Sum.inr (ρ'.symm i)) := by
        simp [inrR]
      rw [h1, h2, h3, hφX]
      have h4 : ρ (Sum.inr (ρ'.symm i)) = Fin.natAdd a i := by
        simp [ρ, ρ']
      rw [h4, Fin.append_right]
      rfl
    have hm : Ideal.span (Set.range fun i => ΦA (MvPowerSeries.X i)) =
        maximalIdeal (logConeBase x Y e N nY nE) := by
      rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))))
        Ideal.Quotient.mk_surjective, ← hgen, Ideal.map_span]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        show ΦA (MvPowerSeries.X i) ∈ _
        rw [ht]
        exact Ideal.subset_span ⟨_, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩
      · rw [Ideal.span_le]
        rintro _ ⟨z, hz, rfl⟩
        rcases hz with ((hz | hz) | hz) | hz
        · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hP0 z (Or.inl (Or.inl hz)))]
          exact zero_mem _
        · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hP0 z (Or.inl (Or.inr hz)))]
          exact zero_mem _
        · obtain ⟨i, rfl⟩ := hz
          rw [← ht]
          exact Ideal.subset_span ⟨i, rfl⟩
        · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hP0 z (Or.inr hz))]
          exact zero_mem _
    have hn : ringKrullDim (logConeBase x Y e N nY nE) = ((f + c : ℕ) : WithBot ℕ∞) := by
      have h1 := ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq hker)
      have h2 : (Finset.univ.filter fun j => nE j = 0).card = c := by
        rw [hc, Fintype.card_subtype]
      rw [← h2]
      exact h1.trans hdimA
    have hbij := cohen_bijective ιA hιA hn _ hm ΦA hΦAC fun i => rfl
    have hβ0 : Function.Bijective β0 := by
      have hfac : ∀ z, β0 z = ΦA (Mε' (ren.symm z)) := fun z => by
        show β0 z = β0 (ren (Mε (Mε' (ren.symm z))))
        rw [hMM, AlgEquiv.apply_symm_apply]
      refine ⟨fun z1 z2 h => ?_, fun y => ?_⟩
      · rw [hfac, hfac] at h
        have h1 := hbij.1 h
        have h2 : Mε (Mε' (ren.symm z1)) = Mε (Mε' (ren.symm z2)) := by rw [h1]
        rw [hMM, hMM] at h2
        exact ren.symm.injective h2
      · obtain ⟨w0, hw0⟩ := hbij.2 y
        exact ⟨ren (Mε w0), by rw [hfac, AlgEquiv.symm_apply_apply, hMM', hw0]⟩
    refine ⟨(RingEquiv.ofBijective β0 hβ0).symm, fun d => ?_⟩
    set z := φ (inrR ((RingEquiv.ofBijective β0 hβ0).symm (Ideal.Quotient.mk _ d))) -
      logStratumMk D (coneStratumSub e nE) d with hz
    have h1 : π z = 0 := by
      rw [hz, map_sub]
      have h2 : π (φ (inrR ((RingEquiv.ofBijective β0 hβ0).symm (Ideal.Quotient.mk _ d)))) =
          β0 ((RingEquiv.ofBijective β0 hβ0).symm (Ideal.Quotient.mk _ d)) := rfl
      rw [h2, ← RingEquiv.ofBijective_apply β0 hβ0, RingEquiv.apply_symm_apply]
      show Ideal.Quotient.mk _ d - Ideal.Quotient.factor hrad (Ideal.Quotient.mk _ d) = 0
      rw [Ideal.Quotient.factor_mk, sub_self]
    obtain ⟨d0, hd0⟩ := Ideal.Quotient.mk_surjective z
    rw [← hd0] at h1 ⊢
    have h3 : d0 ∈ RingHom.ker (algebraMap D (logGr x Y e N nY nE)) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      rw [← Ideal.Quotient.factor_mk hrad]
      exact h1
    rw [hker] at h3
    have h4 := Ideal.mem_map_of_mem (Ideal.Quotient.mk
      (Ideal.span (Set.range (coneStratumSub e nE))).radical) h3
    rw [Ideal.map_span] at h4
    refine (Ideal.span_le.mpr ?_) h4
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with (⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩
    · exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
    · exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
    · have h5 : Ideal.Quotient.mk (Ideal.span (Set.range (coneStratumSub e nE))).radical (e j) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        refine Ideal.le_radical (Ideal.subset_span ⟨(Finset.univ.filter fun j => 0 < nE j).equivFin
          ⟨j, by simp [hj]⟩, ?_⟩)
        simp [coneStratumSub]
      rw [SetLike.mem_coe, h5]
      exact zero_mem _

theorem coneStratum_projection (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [Nontrivial (logStratum D (coneStratumFamily e nE))] (hw1 : ∀ j, nY j ≤ N) :
    ∃ φ : MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE))) →+*
        logStratum D (coneStratumFamily e nE),
      IsReductionProjection (logStratum D (coneStratumFamily e nE)) φ ∧
      IsTorsionFreeVia (logStratum D (coneStratumFamily e nE)) φ ∧
      (∀ j, φ (MvPowerSeries.X (Sum.inl j)) = logStratumMk D (coneStratumFamily e nE) (Y j)) ∧
      (∀ k, φ (MvPowerSeries.X (Sum.inr (Sum.inl k))) =
        logStratumMk D (coneStratumFamily e nE) (u k)) ∧
      (∀ j : {j : Fin s // nE j = 0}, φ (MvPowerSeries.X (Sum.inr (Sum.inr j))) =
        logStratumMk D (coneStratumFamily e nE) (e j.1)) ∧
      Function.Surjective (MvPolynomial.eval₂Hom φ
        fun i => logStratumMk D (coneStratumFamily e nE) (x i)) ∧
      ∃ α : logConeBase x Y e N nY nE ≃+* MvPowerSeries (ConeStratumFree f nE)
          (ResidueField (logStratum D (coneStratumFamily e nE))),
        ∀ d : D, φ (MvPowerSeries.rename (⇑(Function.Embedding.inr :
            ConeStratumFree f nE ↪ Fin a ⊕ ConeStratumFree f nE))
              (α (Ideal.Quotient.mk _ d))) - logStratumMk D (coneStratumFamily e nE) d ∈
          Ideal.span (Set.range (fun i => logStratumMk D (coneStratumFamily e nE) (x i)) ∪
            Set.range (fun j => logStratumMk D (coneStratumFamily e nE) (Y j))) := by
  exact coneStratum_projection_gen hS hw1 _ (coneStratumSub_span e nE).symm
    (fun i => coneStratum_x_mem_level hS i)

theorem coneStratum_isClassDD (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [Nontrivial (logStratum D (coneStratumFamily e nE))] (hw1 : ∀ j, nY j ≤ N) :
    IsClassDD (logStratum D (coneStratumFamily e nE)) := by
  have hG := coneStratumSub_isLogGerm hS
  obtain ⟨_, hDD⟩ := logStratum_isClassDD hG
  have key : ∀ I : Ideal D, I = Ideal.span (Set.range (coneStratumSub e nE)) →
      ∀ hI : Nontrivial (D ⧸ I.radical),
        @IsClassDD (D ⧸ I.radical) _
          (@IsLocalRing.of_surjective' D (D ⧸ I.radical) _ _ _ hI (Ideal.Quotient.mk _)
            Ideal.Quotient.mk_surjective) := by
    rintro I rfl hI
    exact hDD
  exact key _ (coneStratumSub_span e nE).symm inferInstance

theorem coneStratum_admissible (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [Nontrivial (logStratum D (coneStratumFamily e nE))] (hw1 : ∀ j, nY j ≤ N)
    {φ : MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE))) →+*
        logStratum D (coneStratumFamily e nE)}
    (hφ : IsReductionProjection (logStratum D (coneStratumFamily e nE)) φ)
    (htf : IsTorsionFreeVia (logStratum D (coneStratumFamily e nE)) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = logStratumMk D (coneStratumFamily e nE) (Y j))
    {F₀ : MonicSystem (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE)))) (Fin m)}
    (hF₀ : IsCharacteristicSystem (logStratum D (coneStratumFamily e nE)) φ
      (fun i => logStratumMk D (coneStratumFamily e nE) (x i)) F₀) :
    F₀.Admissible 0 (Centre.standard (coneStratumWeight (ConeStratumFree f nE) N nY)
      (coneStratumWeight_nonneg (ConeStratumFree f nE) N nY)) := by
  set C : Centre (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE))) :=
    Centre.standard (coneStratumWeight (ConeStratumFree f nE) N nY)
      (coneStratumWeight_nonneg (ConeStratumFree f nE) N nY) with hC
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
  have : IsNoetherianRing D := hS.germ.isNoetherianRing
  have : IsReduced (logStratum D (coneStratumFamily e nE)) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  have hw : ∀ v, C.w v ≤ 1 := by
    rintro (j | t)
    · show (nY j : ℝ) / N ≤ 1
      rw [div_le_one hNpos]
      exact_mod_cast hw1 j
    · show (0 : ℝ) ≤ 1
      exact zero_le_one

  have hmono : ∀ l : ℕ, valuativeMonomialIdeal
      (fun j => logStratumMk D (coneStratumFamily e nE) (Y j)) nY (l * N) ≤ (C.ideal l).map φ := by
    intro l
    rw [valuativeMonomialIdeal, Ideal.span_le]
    rintro _ ⟨β, hβ, rfl⟩
    let b : (Fin a ⊕ ConeStratumFree f nE) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (Sum.elim β 0)
    have hb : familyMonomial C.Y b = ∏ j, MvPowerSeries.X (Sum.inl j) ^ β j := by
      simp [familyMonomial, hC, Centre.standard, b, Fintype.prod_sum_type]
    have hwt : (l : ℝ) ≤ exponentWeight C.w b := by
      have h0 : exponentWeight C.w b = ∑ j, (β j : ℝ) * ((nY j : ℝ) / N) := by
        simp [exponentWeight, hC, Centre.standard, b, Fintype.sum_sum_type, coneStratumWeight]
      have h1 : exponentWeight C.w b = (∑ j, (nY j * β j : ℕ) : ℝ) / N := by
        rw [h0, Finset.sum_div]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [h1, le_div_iff₀ hNpos]
      exact_mod_cast hβ
    have hmem := C.familyMonomial_mem_ideal hwt
    rw [hb] at hmem
    have := Ideal.mem_map_of_mem φ hmem
    simpa [map_prod, map_pow, hY] using this
  have hroot : ∀ i, logStratumMk D (coneStratumFamily e nE) (x i) ∈
      LocalInvariant.rootIdeal hφ.isProjection C 1 := by
    intro i
    have hlev : logStratumMk D (coneStratumFamily e nE) (x i) ∈ valuativeLevel
        (fun j => logStratumMk D (coneStratumFamily e nE) (Y j)) (fun j => (nY j : ℝ)) N := by
      have h := coneStratum_x_mem_level hS i
      have hsm := valuativeLevel_smul_weights
        (fun j => logStratumMk D (coneStratumFamily e nE) (Y j)) (fun j => (nY j : ℝ) / N)
        (N : ℝ) hNpos
      have hwN : ((N : ℝ) • fun j => (nY j : ℝ) / N) = fun j => (nY j : ℝ) := by
        funext j
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [hwN, div_self hNpos.ne'] at hsm
      rw [hsm]
      exact h
    obtain ⟨μ, c, -, hc, heq⟩ := (valuativeLevel_iff_equation _ nY N _).1 hlev
    intro g hg
    refine Descent.liftProjection_one_le_of_eq (μ := μ) (LocalInvariant.rootIdealValuation C)
      (g (logStratumMk D (coneStratumFamily e nE) (x i))) (fun l => g (c l)) ?_ ?_
    · intro l _ _
      exact (LocalInvariant.rootIdeal_map_le hφ.isProjection C l (hmono l (hc l))) g hg
    · have := congrArg g heq
      simpa only [map_add, map_sum, map_mul, map_pow, map_zero] using this
  refine ⟨hw, fun i l hl1 hl => ?_⟩
  have h := (LocalInvariant.rootIdeal_mem_iff_coeff hφ.isProjection C (F₀.monic i)
    (hF₀.map_eq i) 1).1 (hroot i) l (by rw [F₀.natDegree_eq i]; exact hl)
  rw [F₀.natDegree_eq i, mul_one] at h
  simpa using h

private theorem coneStratum_charpoly_mod_dvd {R E V : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [CommRing E] [Algebra R E] [Module.Finite R E] [CommRing V] [IsDomain V]
    {T : R} (hT : T ≠ 0) [(Ideal.span {T}).IsPrime] (hE : ∀ z : E, T • z = 0 → z = 0) (x : E)
    (P : Polynomial R) (hP : P.map (algebraMap R (FractionRing R)) = genericCharpoly R E x)
    (ι : R ⧸ Ideal.span {T} →+* V) (hι : Function.Injective ι)
    (Q : Polynomial (R ⧸ Ideal.span {T}))
    (hQ : IsNilpotent (Polynomial.aeval
      (Ideal.Quotient.mk ((Ideal.span {T}).map (algebraMap R E)) x) Q)) :
    ∃ k : ℕ, ((P.map (Ideal.Quotient.mk (Ideal.span {T}))).map ι).map
        (algebraMap V (FractionRing V)) ∣ ((Q.map ι).map (algebraMap V (FractionRing V))) ^ k := by
  classical
  have hfinR : Module.Finite R (E ⧸ (Ideal.span {T}).map (algebraMap R E)) :=
    Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ R ((Ideal.span {T}).map (algebraMap R E))).toLinearMap
      (Ideal.Quotient.mkₐ_surjective R ((Ideal.span {T}).map (algebraMap R E)))
  have hfinT : Module.Finite (R ⧸ Ideal.span {T}) (E ⧸ (Ideal.span {T}).map (algebraMap R E)) :=
    Module.Finite.of_restrictScalars_finite R _ _
  have hDVR := genericCharpoly_quotient_span_singleton hT hE x P hP
  obtain ⟨k0, hk0⟩ := hQ
  obtain ⟨S, mult, -, -, hsum, hprod⟩ := genericCharpoly_eq_prod_geometricPoint
    (R := R ⧸ Ideal.span {T}) (E := E ⧸ (Ideal.span {T}).map (algebraMap R E))
  set z := Ideal.Quotient.mk ((Ideal.span {T}).map (algebraMap R E)) x with hz
  have hroot : ∀ g : GeometricPoint (R ⧸ Ideal.span {T}) (E ⧸ (Ideal.span {T}).map (algebraMap R E)),
      Polynomial.X - Polynomial.C (g z) ∣
        Q.map (algebraMap (R ⧸ Ideal.span {T}) (AlgebraicClosure (FractionRing (R ⧸ Ideal.span {T})))) := by
    intro g
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map_algebraMap,
      Polynomial.aeval_algHom_apply]
    have h1 : (g (Polynomial.aeval z Q)) ^ k0 = 0 := by rw [← map_pow, hk0, map_zero]
    exact IsNilpotent.eq_zero ⟨k0, h1⟩
  have hdvd1 : (genericCharpoly (R ⧸ Ideal.span {T}) (E ⧸ (Ideal.span {T}).map (algebraMap R E)) z).map
      (algebraMap (FractionRing (R ⧸ Ideal.span {T})) (AlgebraicClosure (FractionRing (R ⧸ Ideal.span {T})))) ∣
      (Q.map (algebraMap (R ⧸ Ideal.span {T}) (AlgebraicClosure (FractionRing (R ⧸ Ideal.span {T}))))) ^
        (∑ g ∈ S, mult g) := by
    rw [hprod z, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun g _ => pow_dvd_pow_of_dvd (hroot g) _
  have hdvd2 : genericCharpoly (R ⧸ Ideal.span {T}) (E ⧸ (Ideal.span {T}).map (algebraMap R E)) z ∣
      (Q.map (algebraMap (R ⧸ Ideal.span {T}) (FractionRing (R ⧸ Ideal.span {T})))) ^
        (∑ g ∈ S, mult g) := by
    rw [← Polynomial.map_dvd_map (algebraMap (FractionRing (R ⧸ Ideal.span {T}))
      (AlgebraicClosure (FractionRing (R ⧸ Ideal.span {T}))))
      (algebraMap (FractionRing (R ⧸ Ideal.span {T}))
        (AlgebraicClosure (FractionRing (R ⧸ Ideal.span {T})))).injective (genericCharpoly_monic z),
      Polynomial.map_pow, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    exact hdvd1
  have hle : nonZeroDivisors (R ⧸ Ideal.span {T}) ≤ (nonZeroDivisors V).comap ι :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective ι hι
  let ιF : FractionRing (R ⧸ Ideal.span {T}) →+* FractionRing V :=
    IsLocalization.map (FractionRing V) ι hle
  have hιF : ιF.comp (algebraMap (R ⧸ Ideal.span {T}) (FractionRing (R ⧸ Ideal.span {T}))) =
      (algebraMap V (FractionRing V)).comp ι := IsLocalization.map_comp hle
  refine ⟨∑ g ∈ S, mult g, ?_⟩
  have h3 := Polynomial.map_dvd ιF hdvd2
  rw [← hDVR, Polynomial.map_pow] at h3
  simp only [Polynomial.map_map, ← RingHom.comp_assoc, hιF] at h3
  simp only [Polynomial.map_map, ← RingHom.comp_assoc]
  exact h3

open Descent in

theorem coneStratum_vertex_initial_dvd {O : Type u} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] {m e f : ℕ} (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (N : ℕ)
    (n : Fin e → ℕ)
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hφ : IsProjection (Completion O) φ) (htf : IsTorsionFreeVia (Completion O) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j))
    (hu : ∀ t, φ (MvPowerSeries.X (Sum.inr t)) = algebraMap O (Completion O) (u t))
    (hsurj : Function.Surjective
      (MvPolynomial.eval₂Hom φ fun i => algebraMap O (Completion O) (x i)))
    (F₀ : MonicSystem (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) (Fin m))
    (hchar : IsCharacteristicSystem (Completion O) φ
      (fun i => algebraMap O (Completion O) (x i)) F₀)
    (hadm : F₀.Admissible 0 (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)))
    (hN : 0 < N) (hn : ∀ j, 0 < n j) :
    letI := (vertexRToE x Y N n φ hY).toAlgebra
    ∃ ι : weightedReesRing (ResidueField (Completion O)) (Fin f) n ⧸
        Ideal.span {weightedReesT (ResidueField (Completion O)) (Fin f) n} →+*
        MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)),
      Function.Injective ι ∧
      (∀ j, ι (Ideal.Quotient.mk _ (weightedReesY (ResidueField (Completion O)) (Fin f) n j)) =
        MvPowerSeries.X (Sum.inl j)) ∧
      (∀ g : MvPowerSeries (Fin f) (ResidueField (Completion O)),
        ι (Ideal.Quotient.mk _ (algebraMap _ _ (MvPowerSeries.rename (R := ResidueField
          (Completion O)) (⇑(Function.Embedding.inr : Fin f ↪ Fin e ⊕ Fin f)) g))) =
          MvPowerSeries.rename (⇑(Function.Embedding.inr : Fin f ↪ Fin e ⊕ Fin f)) g) ∧
      ∀ (i : Fin m) (Q : Polynomial (weightedReesRing (ResidueField (Completion O)) (Fin f) n ⧸
          Ideal.span {weightedReesT (ResidueField (Completion O)) (Fin f) n})),
        IsNilpotent (Polynomial.aeval (Ideal.Quotient.mk ((Ideal.span
          {weightedReesT (ResidueField (Completion O)) (Fin f) n}).map
            (algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
              (vertexAlgebraE x Y N n)))
          (vertexX (fun i => algebraMap O (Completion O) (x i))
            (fun j => algebraMap O (Completion O) (Y j)) N n i)) Q) →
        ∃ k : ℕ, ((F₀.initialSystem (vertexWeightZero n N)).f i).map
            (algebraMap (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)))
              (FractionRing (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))))) ∣
          ((Q.map ι).map (algebraMap (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)))
              (FractionRing (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)))))) ^ k := by
  classical
  letI algRE := (vertexRToE x Y N n φ hY).toAlgebra
  obtain ⟨φT, hφTY, hφTc⟩ := weightedRees_quotient_T_equiv
    (κ := ResidueField (Completion O)) (υ := Fin f) (e := n) hn
  let L : MvPolynomial (Fin e) (MvPowerSeries (Fin f) (ResidueField (Completion O))) →+*
      MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) :=
    MvPolynomial.eval₂Hom (genericInitialLiftU (ResidueField (Completion O)) e f).toRingHom
      (fun j => MvPowerSeries.X (Sum.inl j))
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    ext b m
    have h1 := congrArg (MvPowerSeries.coeff
      (Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr m)) hp
    rw [map_zero] at h1
    change MvPowerSeries.coeff _ (MvPolynomial.eval₂ _ _ p) = 0 at h1
    rw [genericInitialProof_evalLift_coeff] at h1
    simpa using h1
  have hspec : ∀ (i : ℕ) (g : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)))
      (z : weightedReesRing (ResidueField (Completion O)) (Fin f) n),
      (z : LaurentPolynomial (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)))) =
        LaurentPolynomial.C g * LaurentPolynomial.T (-(i : ℤ)) →
      L (φT (Ideal.Quotient.mk _ z)) =
        fun c => if weightedReesWt n c = i then MvPowerSeries.coeff c g else 0 := by
    intro i g z hz
    ext c
    obtain ⟨b, m, rfl⟩ := genericInitialProof_decompose c
    change MvPowerSeries.coeff _ (MvPolynomial.eval₂ _ _ (φT (Ideal.Quotient.mk _ z))) = _
    rw [genericInitialProof_evalLift_coeff]
    change MvPowerSeries.coeff m (MvPolynomial.coeff b (φT (Ideal.Quotient.mk _ z))) =
      if weightedReesWt n (Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr m) = i then
        MvPowerSeries.coeff (Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr m) g else 0
    rw [genericInitialProof_weightedReesWt_sum]
    by_cases h : (b.sum fun s k => k * n s) = i
    · have hq : MvPolynomial.coeff b (φT (Ideal.Quotient.mk _ z)) =
          (fun n' => MvPowerSeries.coeff (Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr n') g :
            MvPowerSeries (Fin f) (ResidueField (Completion O))) := by
        rw [hφTc i g z hz b, if_pos h]
      rw [hq, if_pos h]
      rfl
    · have hq : MvPolynomial.coeff b (φT (Ideal.Quotient.mk _ z)) = 0 := by
        rw [hφTc i g z hz b, if_neg h]
        rfl
      rw [hq, if_neg h, map_zero]
  have hlift : ∀ g : MvPowerSeries (Fin f) (ResidueField (Completion O)),
      genericInitialLiftU (ResidueField (Completion O)) e f g =
        MvPowerSeries.rename (R := ResidueField (Completion O))
          (⇑(Function.Embedding.inr : Fin f ↪ Fin e ⊕ Fin f)) g := by
    intro g
    ext c
    obtain ⟨b, m, rfl⟩ := genericInitialProof_decompose c
    rw [genericInitialProof_liftU_coeff]
    by_cases hb : b = 0
    · subst hb
      rw [if_pos rfl, Finsupp.mapDomain_zero, zero_add]
      have h1 := MvPowerSeries.coeff_embDomain_rename (R := ResidueField (Completion O))
        (Function.Embedding.inr : Fin f ↪ Fin e ⊕ Fin f) g m
      rw [Finsupp.embDomain_eq_mapDomain] at h1
      exact h1.symm
    · rw [if_neg hb, MvPowerSeries.coeff_rename_eq_zero]
      rintro ⟨d, hd⟩
      apply hb
      ext j
      have h1 := congrArg (fun c => c (Sum.inl j)) hd
      rw [Finsupp.mapDomain_notin_range _ _ (by simp), genericInitialProof_mapDomain_sum_apply_inl] at h1
      exact h1.symm
  refine ⟨L.comp φT.toRingHom, hLinj.comp φT.injective, fun j => ?_, fun g => ?_, ?_⟩
  · show L (φT _) = _
    rw [hφTY]
    simp [L]
  · show L (φT _) = _
    rw [hspec 0 (MvPowerSeries.rename (R := ResidueField (Completion O))
        (⇑(Function.Embedding.inr : Fin f ↪ Fin e ⊕ Fin f)) g) _ (by
      rw [Subalgebra.coe_algebraMap, ← LaurentPolynomial.C_eq_algebraMap]
      simp [LaurentPolynomial.T_zero]),
      ← hlift, genericInitialProof_eps_liftU n hn]
  · intro i Q hQ
    have hfinE := vertexRees_finite x Y u N n φ hφ htf hY hu hsurj F₀ hchar hadm hN hn
    obtain ⟨hrE, hcE⟩ := vertexRees_rank_charpoly x Y u N n φ hφ htf hY hu hsurj F₀ hchar hadm hN hn
    haveI : IsNoetherianRing (weightedReesRing (ResidueField (Completion O)) (Fin f) n) :=
      weightedReesRing_isNoetherianRing (κ := ResidueField (Completion O)) (υ := Fin f) (e := n)
    haveI := weightedReesT_span_isPrime (κ := ResidueField (Completion O)) (υ := Fin f) (e := n) hn
    haveI := hfinE
    have hT0 : weightedReesT (ResidueField (Completion O)) (Fin f) n ≠ 0 := by
      intro h
      have h1 := congrArg Subtype.val h
      exact (LaurentPolynomial.isUnit_T 1).ne_zero h1
    have hE : ∀ z : vertexAlgebraE x Y N n,
        weightedReesT (ResidueField (Completion O)) (Fin f) n • z = 0 → z = 0 := by
      intro z hz
      have hcoe : ((weightedReesT (ResidueField (Completion O)) (Fin f) n • z :
          vertexAlgebraE x Y N n) : Laurent (Completion O) 1) =
          AddMonoidAlgebra.single (fun _ => (1 : ℤ)) 1 * (z : Laurent (Completion O) 1) := by
        rw [Algebra.smul_def, Subalgebra.coe_mul]
        congr 1
        change vertexReesMap φ (AddMonoidAlgebra.single 1 1) = _
        rw [vertexReesMap_single, map_one]
      have hunit : IsUnit (AddMonoidAlgebra.single (fun _ : Fin 1 => (1 : ℤ))
          (1 : Completion O)) := by
        refine ⟨⟨AddMonoidAlgebra.single (fun _ => (1 : ℤ)) 1,
          AddMonoidAlgebra.single (fun _ => (-1 : ℤ)) 1, ?_, ?_⟩, rfl⟩
        · rw [AddMonoidAlgebra.single_mul_single, one_mul]
          convert AddMonoidAlgebra.one_def.symm using 2
          funext j
          simp
        · rw [AddMonoidAlgebra.single_mul_single, one_mul]
          convert AddMonoidAlgebra.one_def.symm using 2
          funext j
          simp
      apply Subtype.ext
      have h2 := congrArg Subtype.val hz
      rw [hcoe] at h2
      exact (hunit.mul_right_eq_zero).mp h2
    have hmon : (F₀.f i).coeff F₀.deg = 1 := by
      rw [← F₀.natDegree_eq i]
      exact (F₀.monic i).leadingCoeff
    have hmem : ∀ m, m ≤ F₀.deg →
        LaurentPolynomial.C ((F₀.f i).coeff m) *
          LaurentPolynomial.T (-((N * (F₀.deg - m) : ℕ) : ℤ)) ∈
        weightedReesRing (ResidueField (Completion O)) (Fin f) n := by
      intro m hm
      rcases Nat.eq_or_lt_of_le hm with h | h
      · rw [h, hmon, Nat.sub_self, mul_zero]
        simp only [Nat.cast_zero, neg_zero, LaurentPolynomial.T_zero, mul_one, map_one]
        exact one_mem _
      · apply genericInitialProof_mem_rees n N hN (F₀.deg - m)
        have h1 := hadm.2 i (F₀.deg - m) (by omega) (by omega)
        rw [show F₀.deg - (F₀.deg - m) = m by omega] at h1
        simpa [Polynomial.taylor_zero] using h1
    let r : ℕ → weightedReesRing (ResidueField (Completion O)) (Fin f) n :=
      fun m => if h : m ≤ F₀.deg then ⟨_, hmem m h⟩ else 0
    have hr0 : ∀ m, ¬ m ≤ F₀.deg → r m = 0 := fun m hm => by simp only [r, dif_neg hm]
    have hrT : ∀ m, m ≤ F₀.deg → r m * weightedReesT (ResidueField (Completion O)) (Fin f) n ^
        (N * (F₀.deg - m)) = algebraMap (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)))
          (weightedReesRing (ResidueField (Completion O)) (Fin f) n) ((F₀.f i).coeff m) := by
      intro m hm
      apply Subtype.ext
      simp only [r, dif_pos hm, Subalgebra.coe_mul, SubmonoidClass.coe_pow, Subalgebra.coe_algebraMap]
      change LaurentPolynomial.C _ * LaurentPolynomial.T _ * LaurentPolynomial.T 1 ^ _ = _
      rw [mul_assoc, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
      rw [show (-((N * (F₀.deg - m) : ℕ) : ℤ) + ((N * (F₀.deg - m) : ℕ) : ℤ) * 1) = 0 by ring,
        LaurentPolynomial.T_zero, mul_one]
      rfl
    have hrv : ∀ m (hm : m ≤ F₀.deg), ((r m : weightedReesRing (ResidueField (Completion O)) (Fin f) n) :
        LaurentPolynomial (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)))) =
        LaurentPolynomial.C ((F₀.f i).coeff m) *
          LaurentPolynomial.T (-((N * (F₀.deg - m) : ℕ) : ℤ)) := fun m hm => by
      simp only [r, dif_pos hm]
    clear_value r
    have hP := genericInitialProof_poly_of_scaled _ hT0 N F₀.deg (F₀.f i) _
      ((Polynomial.natDegree_map_le).trans (F₀.natDegree_eq i).le) r hrT hr0 (hcE i)
    obtain ⟨k, hk⟩ := coneStratum_charpoly_mod_dvd hT0 hE (vertexX _ _ N n i) _ hP
      (L.comp φT.toRingHom) (hLinj.comp φT.injective) Q hQ
    refine ⟨k, ?_⟩
    have hin : (((∑ m ∈ Finset.range (F₀.deg + 1), Polynomial.monomial m (r m)).map
        (Ideal.Quotient.mk _)).map (L.comp φT.toRingHom)) =
        (F₀.initialSystem (vertexWeightZero n N)).f i := by
      refine Polynomial.ext fun m => ?_
      rw [genericInitialProof_initialSystem_coeff, Polynomial.coeff_map, Polynomial.coeff_map]
      have hPm : (∑ k ∈ Finset.range (F₀.deg + 1), Polynomial.monomial k (r k)).coeff m = r m := by
        rw [Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_monomial_apply]
        rw [Finset.sum_eq_single m (fun k _ hk => if_neg hk) (fun hm => by
          rw [Finset.mem_range, not_lt] at hm
          rw [if_pos rfl, hr0 m (by omega)]), if_pos rfl]
      rw [hPm]
      split_ifs with h1 h2
      · have hr1 : r m = 1 := by
          apply Subtype.ext
          rw [hrv m h1.le, h1, hmon, Nat.sub_self, mul_zero]
          simp
        rw [hr1, map_one, map_one]
      · show L (φT (Ideal.Quotient.mk _ (r m))) = _
        rw [hspec (N * (F₀.deg - m)) _ (r m) (hrv m h2.le),
          genericInitialProof_weightedPart_eq n N hN _ _ h2]
      · rw [hr0 m (by omega), map_zero, map_zero]
    rw [← hin]
    exact hk

end ConeStratumSteps

section L7Transport

variable {S : Type u} [CommRing S] [IsLocalRing S]

def coneStratumL7CompEquiv (hc : IsAdicComplete (maximalIdeal S) S) : S ≃+* Descent.Completion S :=
  RingEquiv.ofBijective (algebraMap S (Descent.Completion S))
    (AdicCompletion.of_bijective_iff.2 hc)

theorem coneStratumL7CompEquiv_apply (hc : IsAdicComplete (maximalIdeal S) S) (y : S) :
    coneStratumL7CompEquiv hc y = algebraMap S (Descent.Completion S) y := rfl

variable {σ : Type*} [Fintype σ]

def coneStratumL7Coeff {S' : Type*} [CommRing S'] [IsLocalRing S'] (E : S ≃+* S') (σ : Type*) :
    MvPowerSeries σ (ResidueField S) ≃+* MvPowerSeries σ (ResidueField S') where
  toFun := MvPowerSeries.map (ResidueField.mapEquiv E : ResidueField S →+* ResidueField S')
  invFun := MvPowerSeries.map ((ResidueField.mapEquiv E).symm : ResidueField S' →+* ResidueField S)
  left_inv F := by
    ext c
    simp [MvPowerSeries.coeff_map]
  right_inv F := by
    ext c
    simp [MvPowerSeries.coeff_map]
  map_mul' := map_mul _
  map_add' := map_add _

theorem coneStratumL7_isProjection {S' : Type*} [CommRing S'] [IsLocalRing S'] (E : S ≃+* S')
    {φ : MvPowerSeries σ (ResidueField S) →+* S} (hφ : IsProjection S φ) :
    IsProjection S' ((E : S →+* S').comp (φ.comp (coneStratumL7Coeff E σ).symm.toRingHom)) where
  injective := E.injective.comp (hφ.injective.comp (coneStratumL7Coeff E σ).symm.injective)
  isLocalHom := by
    have := hφ.isLocalHom
    have := IsLocalHom.of_surjective ((coneStratumL7Coeff E σ).symm.toRingHom)
      (coneStratumL7Coeff E σ).symm.surjective
    have := IsLocalHom.of_surjective (E : S →+* S') E.surjective
    have := RingHom.isLocalHom_comp φ (coneStratumL7Coeff E σ).symm.toRingHom
    exact RingHom.isLocalHom_comp _ _
  residue_apply_C := fun c => by
    simp only [RingHom.comp_apply, RingHom.coe_coe, RingEquiv.toRingHom_eq_coe]
    have h1 : (coneStratumL7Coeff E σ).symm (MvPowerSeries.C c) =
        MvPowerSeries.C ((ResidueField.mapEquiv E).symm c) := by
      show MvPowerSeries.map ((ResidueField.mapEquiv E).symm : ResidueField S' →+* ResidueField S)
        (MvPowerSeries.C c) = _
      rw [MvPowerSeries.map_C]
      rfl
    rw [h1]
    have key : ∀ y : S, residue S' (E y) = ResidueField.mapEquiv E (residue S y) := fun y =>
      (ResidueField.map_residue (E : S →+* S') y).symm
    rw [key, hφ.residue_apply_C]
    exact (ResidueField.mapEquiv E).apply_symm_apply c
  finite := (RingHom.Finite.of_surjective _ E.surjective).comp
      (hφ.finite.comp (RingHom.Finite.of_surjective _ (coneStratumL7Coeff E σ).symm.surjective))

theorem coneStratumL7_isCharSystem {S' : Type*} [CommRing S'] [IsLocalRing S'] (E : S ≃+* S')
    {φ : MvPowerSeries σ (ResidueField S) →+* S} (hφ : IsProjection S φ) {ι : Type*}
    {x : ι → S} {F : MonicSystem (MvPowerSeries σ (ResidueField S)) ι}
    (hF : IsCharacteristicSystem S φ x F) :
    IsCharacteristicSystem S' ((E : S →+* S').comp (φ.comp (coneStratumL7Coeff E σ).symm.toRingHom))
      (fun i => E (x i)) (F.map (coneStratumL7Coeff E σ).toRingHom) := by
  have : IsDomain (MvPowerSeries σ (ResidueField S)) := NoZeroDivisors.to_isDomain _
  have : IsDomain (MvPowerSeries σ (ResidueField S')) := NoZeroDivisors.to_isDomain _
  set φ' := (E : S →+* S').comp (φ.comp (coneStratumL7Coeff E σ).symm.toRingHom) with hφ'
  have hφ'p := coneStratumL7_isProjection E hφ
  let : Algebra (MvPowerSeries σ (ResidueField S)) S := φ.toAlgebra
  let : Algebra (MvPowerSeries σ (ResidueField S')) S' := φ'.toAlgebra
  let : Algebra (MvPowerSeries σ (ResidueField S)) (MvPowerSeries σ (ResidueField S')) :=
    (coneStratumL7Coeff E σ).toRingHom.toAlgebra
  let : Algebra (MvPowerSeries σ (ResidueField S)) S' :=
    (φ'.comp (coneStratumL7Coeff E σ).toRingHom).toAlgebra
  have : IsScalarTower (MvPowerSeries σ (ResidueField S)) (MvPowerSeries σ (ResidueField S')) S' :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hA : Module.Finite (MvPowerSeries σ (ResidueField S)) S := hφ.finite
  have hA' : Module.Finite (MvPowerSeries σ (ResidueField S')) S' := hφ'p.finite
  have hcomm : ∀ a, φ' (coneStratumL7Coeff E σ a) = E (φ a) := fun a => by
    simp [hφ']
  let β : S ≃ₐ[MvPowerSeries σ (ResidueField S)] S' :=
    { E with commutes' := fun a => (hcomm a).symm }
  have hbij : Function.Bijective (algebraMap (MvPowerSeries σ (ResidueField S))
      (MvPowerSeries σ (ResidueField S'))) := (coneStratumL7Coeff E σ).bijective
  refine ⟨?_, fun i => ?_⟩
  · rw [MonicSystem.map_deg, hF.deg_eq]
    exact (ClassDDTransport.genericRank_eq_of_bijective hbij β).symm
  · have hc := ClassDDTransport.genericCharpoly_eq_of_bijective hbij β (x i)
    have h1 : projectionCharpoly S' φ' (E (x i)) =
        (projectionCharpoly S φ (x i)).map (ClassDDTransport.fracMap hbij.1) := by
      rw [projectionCharpoly, projectionCharpoly, dif_pos hA', dif_pos hA]
      exact hc
    rw [h1, ← hF.map_eq i, MonicSystem.map_f, Polynomial.map_map, Polynomial.map_map]
    congr 1
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply]
    rw [ClassDDTransport.fracMap_algebraMap]
    rfl

theorem coneStratumL7_map_ideal_le {τ : Type*} [Fintype τ] {k k' : Type*} [Field k] [Field k']
    (ψ : MvPowerSeries σ k →+* MvPowerSeries τ k') (e : σ ≃ τ)
    (hψ : ∀ s, ψ (MvPowerSeries.X s) = MvPowerSeries.X (e s)) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hw' : ∀ t, 0 ≤ (w ∘ e.symm) t) (a : ℝ) :
    ((Centre.standard (k := k) w hw).ideal a).map ψ ≤
      (Centre.standard (k := k') (w ∘ e.symm) hw').ideal a := by
  rw [Ideal.map_le_iff_le_comap, Centre.ideal, Ideal.span_le]
  rintro _ ⟨b, hb, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap]
  let b' : τ →₀ ℕ := Finsupp.equivMapDomain e b
  have hfam : ψ (familyMonomial (Centre.standard (k := k) w hw).Y b) =
      familyMonomial (Centre.standard (k := k') (w ∘ e.symm) hw').Y b' := by
    simp only [familyMonomial, Centre.standard, map_prod, map_pow, hψ, b',
      Finsupp.equivMapDomain_apply]
    exact (Fintype.prod_equiv e _ _ fun s => by simp).trans rfl
  rw [hfam]
  refine Centre.familyMonomial_mem_ideal _ ?_
  have hwt : exponentWeight (w ∘ e.symm) b' = exponentWeight w b := by
    simp only [exponentWeight, b', Finsupp.equivMapDomain_apply, Function.comp_apply]
    exact Fintype.sum_equiv e.symm _ _ fun t => rfl
  show a ≤ exponentWeight (w ∘ e.symm) b'
  rw [hwt]
  exact hb

theorem coneStratumL7_admissible_map {τ : Type*} [Fintype τ] {k k' : Type*} [Field k] [Field k']
    {ι : Type*} (ψ : MvPowerSeries σ k →+* MvPowerSeries τ k') (e : σ ≃ τ)
    (hψ : ∀ s, ψ (MvPowerSeries.X s) = MvPowerSeries.X (e s)) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hw' : ∀ t, 0 ≤ (w ∘ e.symm) t) {F : MonicSystem (MvPowerSeries σ k) ι}
    (hF : F.Admissible 0 (Centre.standard w hw)) :
    (F.map ψ).Admissible 0 (Centre.standard (w ∘ e.symm) hw') := by
  refine ⟨fun t => hF.1 (e.symm t), fun i l hl1 hl => ?_⟩
  have h := hF.2 i l hl1 hl
  simp only [Pi.zero_apply, Polynomial.taylor_zero, MonicSystem.map_f, MonicSystem.map_deg,
    Polynomial.coeff_map] at h ⊢
  exact coneStratumL7_map_ideal_le ψ e hψ w hw hw' l (Ideal.mem_map_of_mem ψ h)

theorem coneStratumL7_rename_inr {S' : Type*} [CommRing S'] [IsLocalRing S'] (E : S ≃+* S')
    {τ τ' : Type} [Fintype τ] [Fintype τ'] (a : ℕ) (eqv : τ ≃ τ')
    (g : MvPowerSeries τ (ResidueField S)) :
    MvPowerSeries.rename (⇑(Equiv.sumCongr (Equiv.refl (Fin a)) eqv))
        (coneStratumL7Coeff E (Fin a ⊕ τ)
          (MvPowerSeries.rename (⇑(Function.Embedding.inr : τ ↪ Fin a ⊕ τ)) g)) =
      MvPowerSeries.rename (⇑(Function.Embedding.inr : τ' ↪ Fin a ⊕ τ'))
        (MvPowerSeries.rename (⇑eqv) (coneStratumL7Coeff E τ g)) := by
  have h1 : coneStratumL7Coeff E (Fin a ⊕ τ)
      (MvPowerSeries.rename (⇑(Function.Embedding.inr : τ ↪ Fin a ⊕ τ)) g) =
      MvPowerSeries.rename (⇑(Function.Embedding.inr : τ ↪ Fin a ⊕ τ))
        (coneStratumL7Coeff E τ g) := by
    show MvPowerSeries.map (ResidueField.mapEquiv E : ResidueField S →+* ResidueField S')
      (MvPowerSeries.rename _ g) = MvPowerSeries.rename _
        (MvPowerSeries.map (ResidueField.mapEquiv E : ResidueField S →+* ResidueField S') g)
    exact (MvPowerSeries.rename_map _ _ _).symm
  rw [h1, MvPowerSeries.rename_rename, MvPowerSeries.rename_rename]
  rfl

end L7Transport

section L7Cone

open Descent

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {m e f : ℕ}
  {x : Fin m → O} {Y : Fin e → O} {N : ℕ} {n : Fin e → ℕ}

theorem coneStratumL7_vertexRToE_T
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j)) :
    vertexRToE x Y N n φ hY (weightedReesT (ResidueField (Completion O)) (Fin f) n) =
      vertexT _ _ N n := by
  apply Subtype.ext
  rw [vertexRToE_apply]
  change vertexReesMap φ (AddMonoidAlgebra.single 1 1) = _
  rw [vertexReesMap_single, map_one]
  simp only [vertexT, Laurent.tau, Laurent.monomial]
  congr 1
  funext i
  fin_cases i
  rfl

theorem coneStratumL7_vertexRToE_Y
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j)) (s : Fin e) :
    vertexRToE x Y N n φ hY (weightedReesY (ResidueField (Completion O)) (Fin f) n s) =
      vertexY _ _ N n s := by
  apply Subtype.ext
  rw [vertexRToE_apply]
  change vertexReesMap φ (LaurentPolynomial.C (MvPowerSeries.X (Sum.inl s)) *
    LaurentPolynomial.T (-(n s : ℤ))) = _
  rw [← LaurentPolynomial.single_eq_C_mul_T, vertexReesMap_single, hY]
  rfl

theorem coneStratumL7_vertexRToE_C
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j))
    (g : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) :
    vertexRToE x Y N n φ hY (algebraMap _ _ g) =
      algebraMap (Completion O) (vertexAlgebraE x Y N n) (φ g) := by
  apply Subtype.ext
  rw [vertexRToE_apply]
  change vertexReesMap φ (AddMonoidAlgebra.single 0 g) = _
  rw [vertexReesMap_single]
  rfl

theorem coneStratumL7_mem_span_T (hN : 0 < N) (hn : ∀ j, 0 < n j) {z : O}
    (hz : z ∈ Ideal.span (Set.range x ∪ Set.range Y)) :
    algebraMap (Completion O) (vertexAlgebraE x Y N n) (algebraMap O (Completion O) z) ∈
      Ideal.span {(vertexT (fun i => algebraMap O (Completion O) (x i))
        (fun j => algebraMap O (Completion O) (Y j)) N n)} := by
  set ψ : O →+* vertexAlgebraE x Y N n :=
    (algebraMap (Completion O) (vertexAlgebraE x Y N n)).comp (algebraMap O (Completion O))
  show ψ z ∈ _
  have h : (Ideal.span (Set.range x ∪ Set.range Y)).map ψ ≤ Ideal.span {(vertexT
      (fun i => algebraMap O (Completion O) (x i)) (fun j => algebraMap O (Completion O) (Y j))
      N n)} := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨w, (⟨i, rfl⟩ | ⟨j, rfl⟩), rfl⟩
    · have hx : ψ (x i) = vertexT _ _ N n ^ N * vertexX _ _ N n i := by
        apply Subtype.ext
        simp only [ψ, RingHom.comp_apply, Subalgebra.coe_mul, Subalgebra.coe_pow, vertexT, vertexX,
          Laurent.tau, Laurent.monomial]
        rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, one_mul]
        simp only [Subalgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
          Algebra.algebraMap_self, RingHom.id_apply]
        congr 1
        funext k
        fin_cases k
        simp
      rw [SetLike.mem_coe, hx]
      obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      rw [pow_succ, mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
    · have hy : ψ (Y j) = vertexT _ _ N n ^ (n j) * vertexY _ _ N n j := by
        apply Subtype.ext
        simp only [ψ, RingHom.comp_apply, Subalgebra.coe_mul, Subalgebra.coe_pow, vertexT, vertexY,
          Laurent.tau, Laurent.monomial]
        rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, one_mul]
        simp only [Subalgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
          Algebra.algebraMap_self, RingHom.id_apply]
        congr 1
        funext k
        fin_cases k
        simp
      rw [SetLike.mem_coe, hy]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hn j).ne'
      rw [hk, pow_succ, mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  exact h (Ideal.mem_map_of_mem ψ hz)

end L7Cone

section L7Psi

open Descent

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {m a f : ℕ}
  {x : Fin m → D} {Y : Fin a → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

theorem coneStratumL7_mk_e {j : Fin s} (hj : 0 < nE j) :
    logStratumMk D (coneStratumFamily e nE) (e j) = 0 := by
  rw [logStratumMk, Ideal.Quotient.eq_zero_iff_mem]
  refine Ideal.le_radical (Ideal.subset_span ⟨j, ?_⟩)
  simp [coneStratumFamily, hj]

variable [Nontrivial (logStratum D (coneStratumFamily e nE))]
  [IsNoetherianRing (logStratum D (coneStratumFamily e nE))]

abbrev coneStratumL7Chi (e : Fin s → D) (nE : Fin s → ℕ)
    [Nontrivial (logStratum D (coneStratumFamily e nE))] :
    D →+* Completion (logStratum D (coneStratumFamily e nE)) :=
  (algebraMap _ _).comp (logStratumMk D (coneStratumFamily e nE))

theorem coneStratumL7_psi_mem (z : logVertexAlgebra x Y e N nY nE) :
    AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (coneStratumL7Chi e nE) (z : Laurent D 1) ∈
      vertexAlgebraE (fun i => logStratumMk D (coneStratumFamily e nE) (x i))
        (fun j => logStratumMk D (coneStratumFamily e nE) (Y j)) N nY := by
  obtain ⟨z, hz⟩ := z
  induction hz using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      apply Algebra.subset_adjoin
      left; left
      simp [Laurent.tau, Laurent.monomial]
    · apply Algebra.subset_adjoin
      left; right
      exact ⟨i, by simp [Laurent.monomial]⟩
    · apply Algebra.subset_adjoin
      right
      exact ⟨j, by simp [Laurent.monomial]⟩
    · by_cases hj : 0 < nE j
      · have h0 : coneStratumL7Chi e nE (e j) = 0 := by
          simp [coneStratumL7Chi, coneStratumL7_mk_e hj]
        simp only [Laurent.monomial, AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single]
        erw [h0]
        rw [AddMonoidAlgebra.single_zero]
        exact zero_mem _
      · have hj0 : nE j = 0 := by omega
        simp only [Laurent.monomial, AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single]
        have hdeg : (fun _ : Fin 1 => -((nE j : ℕ) : ℤ)) = 0 := by
          funext k
          simp [hj0]
        rw [hdeg]
        have : (AddMonoidAlgebra.single 0 (coneStratumL7Chi e nE (e j)) :
            Laurent (Completion (logStratum D (coneStratumFamily e nE))) 1) =
            algebraMap (Completion (logStratum D (coneStratumFamily e nE)))
              (Laurent (Completion (logStratum D (coneStratumFamily e nE))) 1)
              (coneStratumL7Chi e nE (e j)) := by
          simp [AddMonoidAlgebra.coe_algebraMap]
        erw [this]
        exact Subalgebra.algebraMap_mem _ _
  | algebraMap r =>
    have : AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (coneStratumL7Chi e nE)
        (algebraMap D (Laurent D 1) r) =
        algebraMap (Completion (logStratum D (coneStratumFamily e nE)))
          (Laurent (Completion (logStratum D (coneStratumFamily e nE))) 1)
          (coneStratumL7Chi e nE r) := by
      simp [AddMonoidAlgebra.coe_algebraMap]
    rw [this]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | mul a b _ _ ha hb =>
    rw [map_mul]
    exact mul_mem ha hb

def coneStratumL7Psi : logVertexAlgebra x Y e N nY nE →+*
    vertexAlgebraE (fun i => logStratumMk D (coneStratumFamily e nE) (x i))
      (fun j => logStratumMk D (coneStratumFamily e nE) (Y j)) N nY :=
  ((AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (coneStratumL7Chi e nE)).comp
    (logVertexAlgebra x Y e N nY nE).val.toRingHom).codRestrict _ fun z => coneStratumL7_psi_mem z

def coneStratumL7Omega {f' : ℕ}
    (c : logConeBase x Y e N nY nE →+* MvPowerSeries (Fin a ⊕ Fin f')
      (ResidueField (Completion (logStratum D (coneStratumFamily e nE))))) :
    MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) →+*
      weightedReesRing (ResidueField (Completion (logStratum D (coneStratumFamily e nE)))) (Fin f') nY ⧸
        Ideal.span {(weightedReesT (ResidueField (Completion (logStratum D (coneStratumFamily e nE))))
          (Fin f') nY)} :=
  MvPolynomial.eval₂Hom ((Ideal.Quotient.mk _).comp ((algebraMap _ _).comp c))
    (Sum.elim (fun j => Ideal.Quotient.mk _ (weightedReesY _ (Fin f') nY j)) 0)

theorem coneStratumL7_psi_T :
    coneStratumL7Psi (logVertexT x Y e N nY nE) =
      vertexT (fun i => logStratumMk D (coneStratumFamily e nE) (x i) |> algebraMap _
        (Completion (logStratum D (coneStratumFamily e nE))))
        (fun j => logStratumMk D (coneStratumFamily e nE) (Y j) |> algebraMap _
        (Completion (logStratum D (coneStratumFamily e nE)))) N nY := by
  apply Subtype.ext
  simp [coneStratumL7Psi, logVertexT, vertexT, Laurent.tau, Laurent.monomial]

theorem coneStratumL7_psi_X (i : Fin m) :
    coneStratumL7Psi (logVertexX x Y e N nY nE i) =
      vertexX (fun i => logStratumMk D (coneStratumFamily e nE) (x i) |> algebraMap _
        (Completion (logStratum D (coneStratumFamily e nE))))
        (fun j => logStratumMk D (coneStratumFamily e nE) (Y j) |> algebraMap _
        (Completion (logStratum D (coneStratumFamily e nE)))) N nY i := by
  apply Subtype.ext
  simp [coneStratumL7Psi, logVertexX, vertexX, Laurent.monomial]

theorem coneStratumL7_psi_Y (j : Fin a) :
    coneStratumL7Psi (logVertexY x Y e N nY nE j) =
      vertexY (fun i => logStratumMk D (coneStratumFamily e nE) (x i) |> algebraMap _
        (Completion (logStratum D (coneStratumFamily e nE))))
        (fun j => logStratumMk D (coneStratumFamily e nE) (Y j) |> algebraMap _
        (Completion (logStratum D (coneStratumFamily e nE)))) N nY j := by
  apply Subtype.ext
  simp [coneStratumL7Psi, logVertexY, vertexY, Laurent.monomial]

theorem coneStratumL7_psi_E {j : Fin s} (hj : 0 < nE j) :
    coneStratumL7Psi (logVertexE x Y e N nY nE j) = 0 := by
  apply Subtype.ext
  simp [coneStratumL7Psi, logVertexE, Laurent.monomial, coneStratumL7_mk_e hj]

theorem coneStratumL7_psi_algebraMap (d : D) :
    coneStratumL7Psi (algebraMap D (logVertexAlgebra x Y e N nY nE) d) =
      algebraMap (Completion (logStratum D (coneStratumFamily e nE))) _
        (coneStratumL7Chi e nE d) := by
  apply Subtype.ext
  simp [coneStratumL7Psi, AddMonoidAlgebra.coe_algebraMap]

theorem coneStratumL7_Tmap {f' : ℕ}
    (φh : MvPowerSeries (Fin a ⊕ Fin f')
      (ResidueField (Completion (logStratum D (coneStratumFamily e nE)))) →+*
      Completion (logStratum D (coneStratumFamily e nE)))
    (hYh : ∀ j, φh (MvPowerSeries.X (Sum.inl j)) = algebraMap _
      (Completion (logStratum D (coneStratumFamily e nE)))
      (logStratumMk D (coneStratumFamily e nE) (Y j))) :
    letI := (vertexRToE (fun i => logStratumMk D (coneStratumFamily e nE) (x i))
      (fun j => logStratumMk D (coneStratumFamily e nE) (Y j)) N nY φh hYh).toAlgebra
    (Ideal.span {(weightedReesT (ResidueField (Completion (logStratum D (coneStratumFamily e nE))))
        (Fin f') nY)}).map
      (algebraMap (weightedReesRing (ResidueField (Completion (logStratum D (coneStratumFamily e nE))))
          (Fin f') nY) (vertexAlgebraE (fun i => logStratumMk D (coneStratumFamily e nE) (x i))
            (fun j => logStratumMk D (coneStratumFamily e nE) (Y j)) N nY)) =
      Ideal.span {(vertexT (fun i => algebraMap _
        (Completion (logStratum D (coneStratumFamily e nE))) (logStratumMk D (coneStratumFamily e nE) (x i)))
        (fun j => algebraMap _ (Completion (logStratum D (coneStratumFamily e nE)))
          (logStratumMk D (coneStratumFamily e nE) (Y j))) N nY)} := by
  letI := (vertexRToE (fun i => logStratumMk D (coneStratumFamily e nE) (x i))
    (fun j => logStratumMk D (coneStratumFamily e nE) (Y j)) N nY φh hYh).toAlgebra
  rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (fun z => Ideal.span {z}) (coneStratumL7_vertexRToE_T φh hYh)

set_option maxHeartbeats 1600000 in
theorem coneStratumL7_nilpotent {p₀ N₀ : ℕ} {u : Fin f → D}
    (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) [IsDomain (logConeBase x Y e N nY nE)]
    {F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)}
    (hF : IsLogConeSystem x Y e N nY nE F) {f' : ℕ}
    (φh : MvPowerSeries (Fin a ⊕ Fin f')
      (ResidueField (Completion (logStratum D (coneStratumFamily e nE)))) →+*
      Completion (logStratum D (coneStratumFamily e nE)))
    (hYh : ∀ j, φh (MvPowerSeries.X (Sum.inl j)) = algebraMap _
      (Completion (logStratum D (coneStratumFamily e nE)))
      (logStratumMk D (coneStratumFamily e nE) (Y j)))
    (c : logConeBase x Y e N nY nE →+* MvPowerSeries (Fin a ⊕ Fin f')
      (ResidueField (Completion (logStratum D (coneStratumFamily e nE)))))
    (hc : ∀ d : D, ∃ z ∈ Ideal.span (Set.range (fun i => logStratumMk D (coneStratumFamily e nE) (x i)) ∪
        Set.range (fun j => logStratumMk D (coneStratumFamily e nE) (Y j))),
      φh (c (Ideal.Quotient.mk _ d)) = algebraMap _ (Completion (logStratum D (coneStratumFamily e nE)))
        (logStratumMk D (coneStratumFamily e nE) d + z))
    (i : Fin m) :
    letI := (vertexRToE (fun i => logStratumMk D (coneStratumFamily e nE) (x i))
      (fun j => logStratumMk D (coneStratumFamily e nE) (Y j)) N nY φh hYh).toAlgebra
    IsNilpotent (Polynomial.aeval (Ideal.Quotient.mk ((Ideal.span
      {weightedReesT (ResidueField (Completion (logStratum D (coneStratumFamily e nE)))) (Fin f') nY}).map
        (algebraMap (weightedReesRing (ResidueField (Completion (logStratum D (coneStratumFamily e nE))))
          (Fin f') nY) (vertexAlgebraE (fun i => logStratumMk D (coneStratumFamily e nE) (x i))
            (fun j => logStratumMk D (coneStratumFamily e nE) (Y j)) N nY)))
      (vertexX (fun i => algebraMap _ (Completion (logStratum D (coneStratumFamily e nE)))
          (logStratumMk D (coneStratumFamily e nE) (x i)))
        (fun j => algebraMap _ (Completion (logStratum D (coneStratumFamily e nE)))
          (logStratumMk D (coneStratumFamily e nE) (Y j))) N nY i))
      ((F.f i).map (coneStratumL7Omega c))) := by
  classical
  letI := (vertexRToE (fun i => logStratumMk D (coneStratumFamily e nE) (x i))
    (fun j => logStratumMk D (coneStratumFamily e nE) (Y j)) N nY φh hYh).toAlgebra
  classical
  have hTmap := coneStratumL7_Tmap (x := x) (N := N) (nY := nY) φh hYh
  have hle : Ideal.span {logVertexT x Y e N nY nE} ≤
      ((Ideal.span {(weightedReesT (ResidueField (Completion (logStratum D (coneStratumFamily e nE))))
        (Fin f') nY)}).map
      (algebraMap (weightedReesRing (ResidueField (Completion (logStratum D (coneStratumFamily e nE))))
          (Fin f') nY) (vertexAlgebraE (fun i => logStratumMk D (coneStratumFamily e nE) (x i))
            (fun j => logStratumMk D (coneStratumFamily e nE) (Y j)) N nY))).comap
        coneStratumL7Psi := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
      coneStratumL7_psi_T, hTmap]
    exact Ideal.subset_span rfl
  let Ψb := Ideal.quotientMap _ coneStratumL7Psi hle
  have hmemT : ∀ z ∈ Ideal.span (Set.range (fun i => logStratumMk D (coneStratumFamily e nE) (x i)) ∪
      Set.range (fun j => logStratumMk D (coneStratumFamily e nE) (Y j))),
      algebraMap (Completion (logStratum D (coneStratumFamily e nE)))
        (vertexAlgebraE (fun i => logStratumMk D (coneStratumFamily e nE) (x i))
          (fun j => logStratumMk D (coneStratumFamily e nE) (Y j)) N nY)
        (algebraMap _ (Completion (logStratum D (coneStratumFamily e nE))) z) ∈
      (Ideal.span {(weightedReesT (ResidueField (Completion (logStratum D (coneStratumFamily e nE))))
        (Fin f') nY)}).map
      (algebraMap (weightedReesRing (ResidueField (Completion (logStratum D (coneStratumFamily e nE))))
          (Fin f') nY) (vertexAlgebraE (fun i => logStratumMk D (coneStratumFamily e nE) (x i))
            (fun j => logStratumMk D (coneStratumFamily e nE) (Y j)) N nY)) := by
    intro z hz
    rw [hTmap]
    exact coneStratumL7_mem_span_T hS.N_pos hS.nY_pos hz
  have hcompat : Ψb.comp (logConeMap x Y e N nY nE) =
      (algebraMap (weightedReesRing (ResidueField (Completion (logStratum D (coneStratumFamily e nE))))
        (Fin f') nY ⧸ Ideal.span {(weightedReesT (ResidueField (Completion
          (logStratum D (coneStratumFamily e nE)))) (Fin f') nY)}) _).comp (coneStratumL7Omega c) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
    · obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective r
      obtain ⟨z, hz, hzd⟩ := hc d
      simp only [RingHom.comp_apply, logConeMap, MvPolynomial.eval₂Hom_C, coneStratumL7Omega,
        RingHom.kerLift_mk]
      rw [show algebraMap D (logGr x Y e N nY nE) d =
          Ideal.Quotient.mk _ (algebraMap D (logVertexAlgebra x Y e N nY nE) d) from rfl]
      simp only [Ψb, Ideal.quotientMap_mk, coneStratumL7_psi_algebraMap,
        Ideal.Quotient.algebraMap_quotient_map_quotient]
      rw [show algebraMap (weightedReesRing (ResidueField (Completion
          (logStratum D (coneStratumFamily e nE)))) (Fin f') nY) _ (algebraMap _ _ (c (Ideal.Quotient.mk _ d))) =
          vertexRToE _ _ N nY φh hYh (algebraMap _ _ (c (Ideal.Quotient.mk _ d))) from rfl,
        coneStratumL7_vertexRToE_C, hzd, Ideal.Quotient.eq]
      have hχ : coneStratumL7Chi e nE d = algebraMap _ (Completion (logStratum D (coneStratumFamily e nE)))
          (logStratumMk D (coneStratumFamily e nE) d) := rfl
      rw [hχ, map_add, map_add, sub_add_eq_sub_sub, sub_self, zero_sub, neg_mem_iff]
      exact hmemT z hz
    · rcases v with j | j
      · simp only [RingHom.comp_apply, logConeMap, MvPolynomial.eval₂Hom_X', logConeGen,
          coneStratumL7Omega, Sum.elim_inl, Ψb, Ideal.quotientMap_mk, coneStratumL7_psi_Y,
          Ideal.Quotient.algebraMap_quotient_map_quotient]
        rw [show algebraMap (weightedReesRing (ResidueField (Completion
            (logStratum D (coneStratumFamily e nE)))) (Fin f') nY) _ (weightedReesY _ (Fin f') nY j) =
            vertexRToE _ _ N nY φh hYh (weightedReesY _ (Fin f') nY j) from rfl,
          coneStratumL7_vertexRToE_Y]
      · simp only [RingHom.comp_apply, logConeMap, MvPolynomial.eval₂Hom_X', logConeGen,
          coneStratumL7Omega, Sum.elim_inr, Ψb, Ideal.quotientMap_mk, coneStratumL7_psi_E j.2,
          Pi.zero_apply, map_zero]
  obtain ⟨F', hF', hnil, -, -⟩ := logCone_exists_system hS
  have hfeq : F.f i = F'.f i := by
    have hinj : Function.Injective (algebraMap (MvPolynomial (LogConeVar a nE)
        (logConeBase x Y e N nY nE)) (FractionRing (MvPolynomial (LogConeVar a nE)
          (logConeBase x Y e N nY nE)))) := IsFractionRing.injective _ _
    exact Polynomial.map_injective _ hinj ((hF.map_eq i).trans (hF'.map_eq i).symm)
  have h1 := (hnil i).map Ψb
  rw [Polynomial.hom_eval₂, hcompat] at h1
  have hx : Ψb (logConeX x Y e N nY nE i) = Ideal.Quotient.mk _ (vertexX (fun i => algebraMap _
      (Completion (logStratum D (coneStratumFamily e nE))) (logStratumMk D (coneStratumFamily e nE) (x i)))
      (fun j => algebraMap _ (Completion (logStratum D (coneStratumFamily e nE)))
        (logStratumMk D (coneStratumFamily e nE) (Y j))) N nY i) := by
    simp only [logConeX, Ψb, Ideal.quotientMap_mk, coneStratumL7_psi_X]
  rw [hx, ← Polynomial.eval₂_map] at h1
  rw [hfeq, Polynomial.aeval_def]
  exact h1

end L7Psi

section ConeStratumSteps

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

set_option maxHeartbeats 1600000 in
open Descent in

theorem coneStratum_roots_initial_subset (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)]
    [Nontrivial (logStratum D (coneStratumFamily e nE))] (hw1 : ∀ j, nY j ≤ N)
    {F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)}
    (hF : IsLogConeSystem x Y e N nY nE F)
    {φ : MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE))) →+*
        logStratum D (coneStratumFamily e nE)}
    (hφ : IsReductionProjection (logStratum D (coneStratumFamily e nE)) φ)
    (htf : IsTorsionFreeVia (logStratum D (coneStratumFamily e nE)) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = logStratumMk D (coneStratumFamily e nE) (Y j))
    (hu : ∀ k, φ (MvPowerSeries.X (Sum.inr (Sum.inl k))) =
      logStratumMk D (coneStratumFamily e nE) (u k))
    (he : ∀ j : {j : Fin s // nE j = 0}, φ (MvPowerSeries.X (Sum.inr (Sum.inr j))) =
      logStratumMk D (coneStratumFamily e nE) (e j.1))
    (hsurj : Function.Surjective (MvPolynomial.eval₂Hom φ
      fun i => logStratumMk D (coneStratumFamily e nE) (x i)))
    {α : logConeBase x Y e N nY nE ≃+* MvPowerSeries (ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE)))}
    (hα : ∀ d : D, φ (MvPowerSeries.rename (⇑(Function.Embedding.inr :
        ConeStratumFree f nE ↪ Fin a ⊕ ConeStratumFree f nE))
          (α (Ideal.Quotient.mk _ d))) - logStratumMk D (coneStratumFamily e nE) d ∈
      Ideal.span (Set.range (fun i => logStratumMk D (coneStratumFamily e nE) (x i)) ∪
        Set.range (fun j => logStratumMk D (coneStratumFamily e nE) (Y j))))
    {F₀ : MonicSystem (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE)))) (Fin m)}
    (hF₀ : IsCharacteristicSystem (logStratum D (coneStratumFamily e nE)) φ
      (fun i => logStratumMk D (coneStratumFamily e nE) (x i)) F₀) (i : Fin m)
    (θ : AlgebraicClosure (FractionRing (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE))))))
    (hθ : θ ∈ (((F₀.initialSystem (coneStratumWeight (ConeStratumFree f nE) N nY)).f i).map
      (algebraMap _ (AlgebraicClosure (FractionRing (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE)))))))).roots) :
    (((F.f i).map (coneStratumRestrict a α)).map
      (algebraMap _ (AlgebraicClosure (FractionRing (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE)))))))).IsRoot θ := by
  classical
  have : IsNoetherianRing D := hS.germ.isNoetherianRing
  have : IsAdicComplete (maximalIdeal D) D := hS.germ.isAdicComplete
  have hne : (Ideal.span (Set.range (coneStratumFamily e nE))).radical ≠ ⊤ :=
    Ideal.Quotient.nontrivial_iff.mp inferInstance
  have hc : IsAdicComplete (maximalIdeal (logStratum D (coneStratumFamily e nE)))
      (logStratum D (coneStratumFamily e nE)) := sepFinite_quotient_isAdicComplete _ hne
  have hNpos : 0 < N := hS.N_pos

  set E := coneStratumL7CompEquiv hc with hE
  set eq := Fintype.equivFin (ConeStratumFree f nE) with heq
  set σe : Fin a ⊕ ConeStratumFree f nE ≃ Fin a ⊕ Fin (Fintype.card (ConeStratumFree f nE)) :=
    Equiv.sumCongr (Equiv.refl _) eq with hσe
  set rn := (MvPowerSeries.renameEquiv (ResidueField (Completion
    (logStratum D (coneStratumFamily e nE)))) σe).toRingEquiv with hrn
  set β := (coneStratumL7Coeff E (Fin a ⊕ ConeStratumFree f nE)).trans rn with hβ
  set φ₁ := E.toRingHom.comp
    (φ.comp (coneStratumL7Coeff E (Fin a ⊕ ConeStratumFree f nE)).symm.toRingHom) with hφ₁
  set φh := φ₁.comp rn.symm.toRingHom with hφh
  have hφ₁p := coneStratumL7_isProjection E hφ.isProjection
  have hφhp : IsProjection _ φh :=
    LocalInvariant.admissibleFacts_isProjection_comp hφ₁p rn.symm fun c => by
      simp [hrn, MvPowerSeries.renameEquiv_symm]
  have hβφ : ∀ g, φh (β g) = E (φ g) := fun g => by
    simp [hφh, hφ₁, hβ]

  have hβX : ∀ v, β (MvPowerSeries.X v) = MvPowerSeries.X (σe v) := fun v => by
    simp [hβ, hrn, coneStratumL7Coeff, MvPowerSeries.renameEquiv]
  have hYh : ∀ j, φh (MvPowerSeries.X (Sum.inl j)) = algebraMap _
      (Completion (logStratum D (coneStratumFamily e nE)))
      (logStratumMk D (coneStratumFamily e nE) (Y j)) := fun j => by
    rw [show (MvPowerSeries.X (Sum.inl j) : MvPowerSeries (Fin a ⊕ Fin
      (Fintype.card (ConeStratumFree f nE))) _) = β (MvPowerSeries.X (Sum.inl j)) by
        rw [hβX]; rfl, hβφ, hY]
    rfl
  have huh : ∀ t, φh (MvPowerSeries.X (Sum.inr t)) = algebraMap _
      (Completion (logStratum D (coneStratumFamily e nE)))
      (φ (MvPowerSeries.X (Sum.inr (eq.symm t)))) := fun t => by
    rw [show (MvPowerSeries.X (Sum.inr t) : MvPowerSeries (Fin a ⊕ Fin
      (Fintype.card (ConeStratumFree f nE))) _) = β (MvPowerSeries.X (Sum.inr (eq.symm t))) by
        rw [hβX]; simp [hσe], hβφ]
    rfl
  have htfh : IsTorsionFreeVia _ φh := by
    intro v d hvd
    have h1 : φh v * d = E (φ (β.symm v) * E.symm d) := by
      rw [map_mul, ← hβφ, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    rw [h1, map_eq_zero_iff E E.injective] at hvd
    rcases htf _ _ hvd with h | h
    · left
      simpa using congrArg β h
    · right
      simpa using congrArg E h
  have hsurjh : Function.Surjective (MvPolynomial.eval₂Hom φh fun i =>
      algebraMap (logStratum D (coneStratumFamily e nE))
        (Completion (logStratum D (coneStratumFamily e nE)))
        (logStratumMk D (coneStratumFamily e nE) (x i))) := by
    intro z
    obtain ⟨q, hq⟩ := hsurj (E.symm z)
    refine ⟨MvPolynomial.map β.toRingHom q, ?_⟩
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]
    have h2 : φh.comp β.toRingHom = E.toRingHom.comp φ := RingHom.ext fun g => hβφ g
    rw [h2]
    have h3 := congrArg E hq
    rw [RingEquiv.apply_symm_apply, MvPolynomial.coe_eval₂Hom] at h3
    rw [← h3]
    exact (MvPolynomial.eval₂_comp_left E.toRingHom φ _ q).symm

  have hβc : β.toRingHom = rn.toRingHom.comp
      (coneStratumL7Coeff E (Fin a ⊕ ConeStratumFree f nE)).toRingHom := rfl
  have hcharh : IsCharacteristicSystem (Completion (logStratum D (coneStratumFamily e nE))) φh
      (fun i => algebraMap (logStratum D (coneStratumFamily e nE))
        (Completion (logStratum D (coneStratumFamily e nE)))
        (logStratumMk D (coneStratumFamily e nE) (x i))) (F₀.map β.toRingHom) := by
    have h1 := coneStratumL7_isCharSystem E hφ.isProjection hF₀
    have h2 := LocalInvariant.admissibleFacts_projectionCharpoly_comp hφ₁p rn fun c => by
      simp [hrn, MvPowerSeries.renameEquiv_symm]
    rw [hβc, ← MonicSystem.map_map]
    refine ⟨?_, fun i => ?_⟩
    · rw [MonicSystem.map_deg, h1.deg_eq]
      exact h2.1.symm
    · exact h2.2 _ _ (h1.map_eq i)
  have hw' : ∀ t, 0 ≤ (coneStratumWeight (ConeStratumFree f nE) N nY ∘ σe.symm) t :=
    fun t => coneStratumWeight_nonneg _ _ _ _
  have hwe : coneStratumWeight (ConeStratumFree f nE) N nY ∘ σe.symm =
      vertexWeightZero (f := Fintype.card (ConeStratumFree f nE)) nY N := by
    funext v
    rcases v with j | t
    · simp [hσe, coneStratumWeight, vertexWeightZero]
    · simp [hσe, coneStratumWeight, vertexWeightZero]
  have hadm₀ := coneStratum_admissible hS hw1 hφ htf hY hF₀
  have hadmh : (F₀.map β.toRingHom).Admissible 0 (Centre.standard
      (vertexWeightZero (f := Fintype.card (ConeStratumFree f nE)) nY N)
      (vertexWeightZero_nonneg nY N)) := by
    have h := coneStratumL7_admissible_map β.toRingHom σe (fun v => hβX v) _
      (coneStratumWeight_nonneg _ N nY) hw' hadm₀
    have hC : Centre.standard (k := ResidueField (Completion (logStratum D (coneStratumFamily e nE))))
        (coneStratumWeight (ConeStratumFree f nE) N nY ∘ σe.symm) hw' =
        Centre.standard (vertexWeightZero nY N) (vertexWeightZero_nonneg nY N) := by
      congr 1
    rwa [hC] at h
  obtain ⟨ι, hιinj, hιY, hιg, hdvd⟩ := coneStratum_vertex_initial_dvd
    (fun i => logStratumMk D (coneStratumFamily e nE) (x i))
    (fun j => logStratumMk D (coneStratumFamily e nE) (Y j))
    (fun t => φ (MvPowerSeries.X (Sum.inr (eq.symm t)))) N nY φh hφhp htfh hYh huh hsurjh
    (F₀.map β.toRingHom) hcharh hadmh hNpos hS.nY_pos

  let γ := (coneStratumL7Coeff E (ConeStratumFree f nE)).trans
    (MvPowerSeries.renameEquiv (ResidueField (Completion (logStratum D (coneStratumFamily e nE))))
      eq).toRingEquiv
  have hβren : ∀ g, β (MvPowerSeries.rename (⇑(Function.Embedding.inr :
      ConeStratumFree f nE ↪ Fin a ⊕ ConeStratumFree f nE)) g) =
      MvPowerSeries.rename (⇑(Function.Embedding.inr : Fin (Fintype.card (ConeStratumFree f nE)) ↪
        Fin a ⊕ Fin (Fintype.card (ConeStratumFree f nE)))) (γ g) := fun g =>
    coneStratumL7_rename_inr E a eq g
  let c : logConeBase x Y e N nY nE →+* MvPowerSeries (Fin a ⊕ Fin (Fintype.card (ConeStratumFree f nE)))
      (ResidueField (Completion (logStratum D (coneStratumFamily e nE)))) :=
    (MvPowerSeries.rename (⇑(Function.Embedding.inr : Fin (Fintype.card (ConeStratumFree f nE)) ↪
      Fin a ⊕ Fin (Fintype.card (ConeStratumFree f nE))))).toRingHom.comp
      (γ.toRingHom.comp α.toRingHom)
  have hc : ∀ d : D, ∃ z ∈ Ideal.span (Set.range (fun i => logStratumMk D (coneStratumFamily e nE) (x i)) ∪
      Set.range (fun j => logStratumMk D (coneStratumFamily e nE) (Y j))),
      φh (c (Ideal.Quotient.mk _ d)) = algebraMap _ (Completion (logStratum D (coneStratumFamily e nE)))
        (logStratumMk D (coneStratumFamily e nE) d + z) := by
    intro d
    refine ⟨_, hα d, ?_⟩
    rw [add_sub_cancel]
    show φh (MvPowerSeries.rename _ (γ (α _))) = _
    rw [← hβren, hβφ]
    rfl
  have hnil := coneStratumL7_nilpotent hS hF φh hYh c hc i
  obtain ⟨k, hk⟩ := hdvd i _ hnil

  have hιω : ι.comp (coneStratumL7Omega c) = β.toRingHom.comp (coneStratumRestrict a α) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp only [RingHom.comp_apply, coneStratumL7Omega, MvPolynomial.eval₂Hom_C,
        coneStratumRestrict]
      rw [show c r = MvPowerSeries.rename _ (γ (α r)) from rfl, hιg]
      exact (hβren (α r)).symm
    · rcases v with j | j
      · simp only [RingHom.comp_apply, coneStratumL7Omega, MvPolynomial.eval₂Hom_X',
          coneStratumRestrict, Sum.elim_inl, hιY]
        rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hβX]
        rfl
      · simp only [RingHom.comp_apply, coneStratumL7Omega, MvPolynomial.eval₂Hom_X',
          coneStratumRestrict, Sum.elim_inr, Pi.zero_apply, map_zero]
  have hQ : ((F.f i).map (coneStratumL7Omega c)).map ι =
      ((F.f i).map (coneStratumRestrict a α)).map β.toRingHom := by
    rw [Polynomial.map_map, hιω, ← Polynomial.map_map]
  have hinit : ((F₀.map β.toRingHom).initialSystem (vertexWeightZero nY N)).f i =
      ((F₀.initialSystem (coneStratumWeight (ConeStratumFree f nE) N nY)).f i).map β.toRingHom := by
    have h1 := MonicSystem.transport_initialSystem_map F₀
      (ResidueField.mapEquiv E : ResidueField (logStratum D (coneStratumFamily e nE)) →+*
        ResidueField (Completion (logStratum D (coneStratumFamily e nE))))
      (coneStratumWeight (ConeStratumFree f nE) N nY)
    have h2 := MonicSystem.scaling_initialSystem_map_rename
      (F₀.map (MvPowerSeries.map (ResidueField.mapEquiv E :
        ResidueField (logStratum D (coneStratumFamily e nE)) →+*
          ResidueField (Completion (logStratum D (coneStratumFamily e nE))))))
      σe (coneStratumWeight (ConeStratumFree f nE) N nY)
    rw [hwe, ← hrn] at h2
    have hc' : (coneStratumL7Coeff E (Fin a ⊕ ConeStratumFree f nE)).toRingHom =
        MvPowerSeries.map (ResidueField.mapEquiv E : ResidueField (logStratum D (coneStratumFamily e nE)) →+*
          ResidueField (Completion (logStratum D (coneStratumFamily e nE)))) := rfl
    have hsys : (F₀.map β.toRingHom).initialSystem (vertexWeightZero nY N) =
        (F₀.initialSystem (coneStratumWeight (ConeStratumFree f nE) N nY)).map β.toRingHom := by
      rw [hβc, ← MonicSystem.map_map, ← MonicSystem.map_map, hc', h1, ← h2]
    rw [hsys]
    rfl
  rw [hQ, hinit] at hk

  let fβ := IsFractionRing.ringEquivOfRingEquiv
    (K := FractionRing (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE)))))
    (L := FractionRing (MvPowerSeries (Fin a ⊕ Fin (Fintype.card (ConeStratumFree f nE)))
      (ResidueField (Completion (logStratum D (coneStratumFamily e nE)))))) β
  have hf : ∀ P : Polynomial (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE)))),
      (P.map β.toRingHom).map (algebraMap _ (FractionRing (MvPowerSeries
        (Fin a ⊕ Fin (Fintype.card (ConeStratumFree f nE)))
        (ResidueField (Completion (logStratum D (coneStratumFamily e nE))))))) =
      (P.map (algebraMap _ (FractionRing (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE))))))).map fβ.toRingHom := by
    intro P
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun g => (IsFractionRing.ringEquivOfRingEquiv_algebraMap β g).symm
  rw [hf, hf, ← Polynomial.map_pow] at hk
  have hback : ∀ P : Polynomial (FractionRing (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE))))),
      (P.map fβ.toRingHom).map fβ.symm.toRingHom = P := fun P => by
    rw [Polynomial.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Polynomial.map_id]
  have hk2 := Polynomial.map_dvd fβ.symm.toRingHom hk
  rw [hback, hback] at hk2
  have hk3 := Polynomial.map_dvd (algebraMap (FractionRing (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE)))))
    (AlgebraicClosure (FractionRing (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE))))))) hk2
  have hsc : (algebraMap (FractionRing (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE)))))
      (AlgebraicClosure (FractionRing (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE))))))).comp
      (algebraMap (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE))))
        (FractionRing (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
          (ResidueField (logStratum D (coneStratumFamily e nE)))))) =
      algebraMap _ _ := (IsScalarTower.algebraMap_eq _ _ _).symm
  rw [Polynomial.map_pow, Polynomial.map_map, Polynomial.map_map, hsc] at hk3
  have hroot := Polynomial.isRoot_of_mem_roots hθ
  have h4 := hroot.dvd hk3
  rw [Polynomial.IsRoot, Polynomial.eval_pow] at h4
  exact IsNilpotent.eq_zero ⟨k, h4⟩

section ConeStratumRootsPoint

private theorem coneStratumRoots_mvPolynomial_fin_isIntegrallyClosed {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (n : ℕ) : IsIntegrallyClosed (MvPolynomial (Fin n) R) := by
  induction n with
  | zero => exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingEquiv.symm
  | succ n ih => exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).toRingEquiv.symm

theorem coneStratumRoots_mvPolynomial_isIntegrallyClosed {A κ : Type*} [CommRing A] [IsDomain A] [Field κ]
    {τ : Type} [Fintype τ] (α : A ≃+* MvPowerSeries τ κ) (ν : Type) [Fintype ν] :
    IsIntegrallyClosed (MvPolynomial ν A) := by
  have : IsDomain (MvPowerSeries τ κ) := NoZeroDivisors.to_isDomain _
  have : IsIntegrallyClosed (MvPowerSeries τ κ) := mvPowerSeries_isIntegrallyClosed τ
  have : IsIntegrallyClosed A := IsIntegrallyClosed.of_equiv α.symm
  have := coneStratumRoots_mvPolynomial_fin_isIntegrallyClosed (R := A) (Fintype.card ν)
  exact IsIntegrallyClosed.of_equiv
    (MvPolynomial.renameEquiv A (Fintype.equivFin ν).symm).toRingEquiv

theorem coneStratumRoots_root_point (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)]
    [IsIntegrallyClosed (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))]
    {F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)}
    (hF : IsLogConeSystem x Y e N nY nE F) {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (r : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) →+* Ω) (i : Fin m) {θ : Ω}
    (hθ : ((F.f i).map r).IsRoot θ) :
    ∃ τ : logGr x Y e N nY nE →+* Ω, τ.comp (logConeMap x Y e N nY nE) = r ∧
      τ (logConeX x Y e N nY nE i) = θ := by
  letI := (logConeMap x Y e N nY nE).toAlgebra
  have hfin : Module.Finite (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (logGr x Y e N nY nE) := logConeMap_finite hS
  obtain ⟨S, mult, τ, -, hm, -, hτ, hkey⟩ := genericCharpoly_specialize
    (R := MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (E := logGr x Y e N nY nE) r
  have hP : (F.f i).map (algebraMap _ (FractionRing _)) =
      genericCharpoly (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
        (logGr x Y e N nY nE) (logConeX x Y e N nY nE i) := by
    rw [hF.map_eq i, logConeCharpoly, dif_pos hfin]
  have h2 := (hkey (logConeX x Y e N nY nE i) (F.f i) hP).2
  rw [Polynomial.IsRoot, h2, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hθ
  obtain ⟨g0, -, hg0⟩ := hθ
  rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hg0
  exact ⟨τ g0, hτ g0, (sub_eq_zero.1 (eq_zero_of_pow_eq_zero hg0)).symm⟩

theorem coneStratumRoots_kill (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) {Ω : Type*} [Field Ω]
    (τ : logGr x Y e N nY nE →+* Ω)
    (hτE : ∀ j, 0 < nE j → τ (Ideal.Quotient.mk _ (logVertexE x Y e N nY nE j)) = 0)
    (z : logVertexAlgebra x Y e N nY nE) (k : ℕ)
    (hz : (z : Laurent D 1) ^ k ∈ Ideal.span ((fun j => Laurent.monomial (fun _ => (0 : ℤ)) (e j)) ''
      ((Finset.univ.filter fun j => 0 < nE j : Finset (Fin s)) : Set (Fin s)))) :
    τ (Ideal.Quotient.mk _ z) = 0 := by
  let Q := RingHom.ker (τ.comp (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})))
  have : Q.IsPrime := RingHom.ker_isPrime _
  have hT : logVertexT x Y e N nY nE ∈ Q := by
    rw [RingHom.mem_ker, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
  have hJ : ∀ j ∈ (Finset.univ.filter fun j => 0 < nE j : Finset (Fin s)),
      logVertexE x Y e N nY nE j ∈ Q := fun j hj => by
    rw [RingHom.mem_ker, RingHom.comp_apply]
    exact hτE j (Finset.mem_filter.1 hj).2
  have hsat := logCone_saturation_le hS _ Q hT hJ
  have hzk : z ^ k ∈ Q := hsat (by rw [Ideal.mem_comap]; simpa using hz)
  exact RingHom.mem_ker.1 (this.mem_of_pow_mem k hzk)

end ConeStratumRootsPoint

section ConeStratumRootsWeighted

variable {σ k : Type*} [Fintype σ] [Field k]

theorem coneStratumRoots_coeff_weightedPart (w : σ → ℝ) (c : ℝ) (g : MvPowerSeries σ k) (b : σ →₀ ℕ) :
    MvPowerSeries.coeff b (MonicSystem.weightedPart w c g) =
      if exponentWeight w b = c then MvPowerSeries.coeff b g else 0 := rfl

theorem coneStratumRoots_weightedPart_add (w : σ → ℝ) (c : ℝ) (g h : MvPowerSeries σ k) :
    MonicSystem.weightedPart w c (g + h) =
      MonicSystem.weightedPart w c g + MonicSystem.weightedPart w c h := by
  ext b
  simp only [map_add, coneStratumRoots_coeff_weightedPart]
  split_ifs <;> simp

theorem coneStratumRoots_weightedPart_zero (w : σ → ℝ) (c : ℝ) :
    MonicSystem.weightedPart w c (0 : MvPowerSeries σ k) = 0 := by
  ext b
  simp [coneStratumRoots_coeff_weightedPart]

theorem coneStratumRoots_weightedPart_mul_monomial (w : σ → ℝ) (c : ℝ) (g : MvPowerSeries σ k)
    (n : σ →₀ ℕ) :
    MonicSystem.weightedPart w c (g * MvPowerSeries.monomial n 1) =
      MonicSystem.weightedPart w (c - exponentWeight w n) g * MvPowerSeries.monomial n 1 := by
  ext b
  rw [coneStratumRoots_coeff_weightedPart, MvPowerSeries.coeff_mul_monomial,
    MvPowerSeries.coeff_mul_monomial, coneStratumRoots_coeff_weightedPart]
  by_cases hnb : n ≤ b
  · have hw : exponentWeight w b = exponentWeight w (b - n) + exponentWeight w n := by
      rw [← exponentWeight_add, tsub_add_cancel_of_le hnb]
    rw [if_pos hnb, if_pos hnb, hw]
    by_cases h : exponentWeight w (b - n) = c - exponentWeight w n
    · rw [if_pos h, if_pos (by linarith)]
    · rw [if_neg h, if_neg (fun h' => h (by linarith)), zero_mul]
  · rw [if_neg hnb, if_neg hnb]
    split_ifs <;> rfl

theorem coneStratumRoots_exponentWeight_nonneg {w : σ → ℝ} (hw : ∀ v, 0 ≤ w v) (b : σ →₀ ℕ) :
    0 ≤ exponentWeight w b :=
  Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (hw v)

theorem coneStratumRoots_weightedPart_of_neg {w : σ → ℝ} (hw : ∀ v, 0 ≤ w v) {c : ℝ} (hc : c < 0)
    (g : MvPowerSeries σ k) : MonicSystem.weightedPart w c g = 0 := by
  ext b
  rw [coneStratumRoots_coeff_weightedPart, if_neg (fun h => by
    have := coneStratumRoots_exponentWeight_nonneg hw b; linarith), map_zero]

end ConeStratumRootsWeighted

section ConeStratumRootsKill

variable {τ κ : Type*} [Fintype τ] [Field κ]

def coneStratumKillY : MvPowerSeries (Fin a ⊕ τ) κ →ₐ[κ] MvPowerSeries (Fin a ⊕ τ) κ :=
  (MvPowerSeries.rename (R := κ) (⇑(Function.Embedding.inr : τ ↪ Fin a ⊕ τ))).comp
    (MvPowerSeries.killCompl (R := κ) (Function.Embedding.inr : τ ↪ Fin a ⊕ τ))

theorem coneStratumRoots_exists_embDomain_inr {n : Fin a ⊕ τ →₀ ℕ} (hn : ∀ j, n (Sum.inl j) = 0) :
    ∃ y : τ →₀ ℕ, n = Finsupp.embDomain (Function.Embedding.inr : τ ↪ Fin a ⊕ τ) y := by
  refine ⟨Finsupp.comapDomain Sum.inr n Sum.inr_injective.injOn, ?_⟩
  ext v
  rcases v with j | t
  · rw [hn j, Finsupp.embDomain_of_notMem_range]
    rintro ⟨t, ht⟩
    cases ht
  · rw [show (Sum.inr t : Fin a ⊕ τ) = (Function.Embedding.inr : τ ↪ Fin a ⊕ τ) t from rfl,
      Finsupp.embDomain_apply_self, Finsupp.comapDomain_apply]
    rfl

theorem coneStratumRoots_coeff_killY (g : MvPowerSeries (Fin a ⊕ τ) κ) (n : Fin a ⊕ τ →₀ ℕ) :
    MvPowerSeries.coeff n (coneStratumKillY g) =
      if ∀ j, n (Sum.inl j) = 0 then MvPowerSeries.coeff n g else 0 := by
  by_cases hn : ∀ j, n (Sum.inl j) = 0
  · rw [if_pos hn]
    obtain ⟨y, rfl⟩ := coneStratumRoots_exists_embDomain_inr hn
    rw [coneStratumKillY, AlgHom.comp_apply, MvPowerSeries.coeff_embDomain_rename,
      MvPowerSeries.coeff_killCompl]
  · rw [if_neg hn, coneStratumKillY, AlgHom.comp_apply, MvPowerSeries.coeff_rename_eq_zero]
    rintro ⟨y, hy⟩
    apply hn
    intro j
    rw [← hy, ← Finsupp.embDomain_eq_mapDomain (f := Function.Embedding.inr),
      Finsupp.embDomain_of_notMem_range]
    rintro ⟨t, ht⟩
    cases ht

theorem coneStratumRoots_exponentWeight_sum {w : Fin a ⊕ τ → ℝ} (hw0 : ∀ t, w (Sum.inr t) = 0)
    (n : Fin a ⊕ τ →₀ ℕ) :
    exponentWeight w n = ∑ j, (n (Sum.inl j) : ℝ) * w (Sum.inl j) := by
  rw [exponentWeight, Fintype.sum_sum_type]
  simp [hw0]

theorem coneStratumRoots_weightedPart_zero_eq {w : Fin a ⊕ τ → ℝ} (hwp : ∀ j, 0 < w (Sum.inl j))
    (hw0 : ∀ t, w (Sum.inr t) = 0) (g : MvPowerSeries (Fin a ⊕ τ) κ) :
    MonicSystem.weightedPart w 0 g = coneStratumKillY g := by
  ext n
  rw [coneStratumRoots_coeff_weightedPart, coneStratumRoots_coeff_killY, coneStratumRoots_exponentWeight_sum hw0]
  by_cases hn : ∀ j, n (Sum.inl j) = 0
  · rw [if_pos hn, if_pos (by simp [hn])]
  · rw [if_neg hn, if_neg]
    push Not at hn
    obtain ⟨j, hj⟩ := hn
    have hpos : 0 < (n (Sum.inl j) : ℝ) * w (Sum.inl j) :=
      mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hj) (hwp j)
    have := Finset.single_le_sum (f := fun j => (n (Sum.inl j) : ℝ) * w (Sum.inl j))
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hwp j).le) (Finset.mem_univ j)
    intro h
    linarith

theorem coneStratumRoots_sub_killY_mem (g : MvPowerSeries (Fin a ⊕ τ) κ) :
    g - coneStratumKillY g ∈ Ideal.span (Set.range fun j : Fin a =>
      (MvPowerSeries.X (Sum.inl j) : MvPowerSeries (Fin a ⊕ τ) κ)) := by
  classical
  have hU : ∀ b c : Fin a ⊕ τ →₀ ℕ, b ∈ {b : Fin a ⊕ τ →₀ ℕ | ∃ j, b (Sum.inl j) ≠ 0} → b ≤ c →
      c ∈ {b : Fin a ⊕ τ →₀ ℕ | ∃ j, b (Sum.inl j) ≠ 0} := by
    rintro b c ⟨j, hj⟩ hbc
    exact ⟨j, fun h => hj (by have := hbc (Sum.inl j); omega)⟩
  have hmem : g - coneStratumKillY g ∈ Ideal.span ((fun b => (MvPowerSeries.monomial b (1 : κ) :
      MvPowerSeries (Fin a ⊕ τ) κ)) '' {b : Fin a ⊕ τ →₀ ℕ | ∃ j, b (Sum.inl j) ≠ 0}) := by
    rw [centreIdeal_mem_span_monomial_iff hU]
    intro b hb
    by_contra hno
    apply hb
    have hall : ∀ j, b (Sum.inl j) = 0 := fun j => by
      by_contra h
      exact hno ⟨j, h⟩
    rw [map_sub, coneStratumRoots_coeff_killY, if_pos hall, sub_self]
  refine Ideal.span_le.2 ?_ hmem
  rintro _ ⟨b, ⟨j, hj⟩, rfl⟩
  have hle : Finsupp.single (Sum.inl j) 1 ≤ b :=
    Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj)
  have e : (MvPowerSeries.monomial b (1 : κ) : MvPowerSeries (Fin a ⊕ τ) κ) =
      MvPowerSeries.X (Sum.inl j) * MvPowerSeries.monomial (b - Finsupp.single (Sum.inl j) 1) 1 := by
    rw [MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, one_mul,
      add_tsub_cancel_of_le hle]
  show (MvPowerSeries.monomial b (1 : κ) : MvPowerSeries (Fin a ⊕ τ) κ) ∈ _
  rw [e]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)

theorem coneStratumRoots_killY_X_inr (t : τ) :
    coneStratumKillY (MvPowerSeries.X (Sum.inr t) : MvPowerSeries (Fin a ⊕ τ) κ) =
      MvPowerSeries.X (Sum.inr t) := by
  rw [coneStratumKillY, AlgHom.comp_apply,
    show (Sum.inr t : Fin a ⊕ τ) = (Function.Embedding.inr : τ ↪ Fin a ⊕ τ) t from rfl,
    MvPowerSeries.killCompl_X, MvPowerSeries.rename_X]

end ConeStratumRootsKill

section ConeStratumRootsValues

theorem coneStratumRoots_mem_ker (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) (d : D)
    (hd : logStratumMk D (coneStratumFamily e nE) d ∈
      Ideal.span (Set.range (fun i => logStratumMk D (coneStratumFamily e nE) (x i)) ∪
        Set.range (fun j => logStratumMk D (coneStratumFamily e nE) (Y j)))) :
    d ∈ logConeKer x Y e N nY nE := by
  have hP := (logConeBase_equiv hS).1
  have hKer := logConeKer_eq hS
  have hI : Ideal.span (Set.range (fun i => logStratumMk D (coneStratumFamily e nE) (x i)) ∪
      Set.range (fun j => logStratumMk D (coneStratumFamily e nE) (Y j))) =
      (Ideal.span (Set.range x ∪ Set.range Y)).map (logStratumMk D (coneStratumFamily e nE)) := by
    rw [Ideal.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp]
    rfl
  rw [hI, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hd
  obtain ⟨i, hi, hid⟩ := hd
  have hsub : d - i ∈ (Ideal.span (Set.range (coneStratumFamily e nE))).radical := by
    rw [← Ideal.mk_ker (I := (Ideal.span (Set.range (coneStratumFamily e nE))).radical),
      RingHom.mem_ker, map_sub]
    exact sub_eq_zero.2 hid.symm
  have hle1 : Ideal.span (Set.range x ∪ Set.range Y) ≤ logConeKer x Y e N nY nE := by
    rw [hKer]
    exact Ideal.span_mono Set.subset_union_left
  have hle2 : Ideal.span (Set.range (coneStratumFamily e nE)) ≤ logConeKer x Y e N nY nE := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    unfold coneStratumFamily
    split_ifs with hj
    · rw [hKer]
      exact Ideal.subset_span (Or.inr ⟨j, hj, rfl⟩)
    · exact zero_mem _
  have hle3 := (hP.radical_le_iff).2 hle2
  have : d = i + (d - i) := by ring
  rw [this]
  exact add_mem (hle1 hi) (hle3 hsub)

theorem coneStratumRoots_alpha_eq (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [Nontrivial (logStratum D (coneStratumFamily e nE))]
    {φ : MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE))) →+*
        logStratum D (coneStratumFamily e nE)}
    {α : logConeBase x Y e N nY nE ≃+* MvPowerSeries (ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE)))}
    (hα : ∀ d : D, φ (MvPowerSeries.rename (⇑(Function.Embedding.inr :
        ConeStratumFree f nE ↪ Fin a ⊕ ConeStratumFree f nE))
          (α (Ideal.Quotient.mk _ d))) - logStratumMk D (coneStratumFamily e nE) d ∈
      Ideal.span (Set.range (fun i => logStratumMk D (coneStratumFamily e nE) (x i)) ∪
        Set.range (fun j => logStratumMk D (coneStratumFamily e nE) (Y j))))
    (d : D) (c : MvPowerSeries (ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE))))
    (hdc : logStratumMk D (coneStratumFamily e nE) d - φ (MvPowerSeries.rename (⇑(Function.Embedding.inr :
        ConeStratumFree f nE ↪ Fin a ⊕ ConeStratumFree f nE)) c) ∈
      Ideal.span (Set.range (fun i => logStratumMk D (coneStratumFamily e nE) (x i)) ∪
        Set.range (fun j => logStratumMk D (coneStratumFamily e nE) (Y j)))) :
    α (Ideal.Quotient.mk _ d) = c := by
  obtain ⟨a0, rfl⟩ := α.surjective c
  obtain ⟨d0, rfl⟩ := Ideal.Quotient.mk_surjective a0
  have h1 := hα d0
  have h2 : logStratumMk D (coneStratumFamily e nE) (d - d0) ∈
      Ideal.span (Set.range (fun i => logStratumMk D (coneStratumFamily e nE) (x i)) ∪
        Set.range (fun j => logStratumMk D (coneStratumFamily e nE) (Y j))) := by
    have := add_mem hdc h1
    rw [map_sub]
    convert this using 1
    ring
  have h3 := coneStratumRoots_mem_ker hS _ h2
  congr 1
  exact Ideal.Quotient.eq.2 h3

end ConeStratumRootsValues

section ConeStratumRootsTau

variable [Nontrivial (logStratum D (coneStratumFamily e nE))] {Ω : Type*} [CommRing Ω]

theorem coneStratumRoots_tau_Y
    {α : logConeBase x Y e N nY nE ≃+* MvPowerSeries (ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE)))}
    {ι : MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE))) →+* Ω}
    (τ : logGr x Y e N nY nE →+* Ω)
    (hτ : τ.comp (logConeMap x Y e N nY nE) = ι.comp (coneStratumRestrict a α)) (j : Fin a) :
    τ (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)) = ι (MvPowerSeries.X (Sum.inl j)) := by
  have h1 : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) (logVertexY x Y e N nY nE j) =
      logConeMap x Y e N nY nE (MvPolynomial.X (Sum.inl j)) := by
    rw [logConeMap, MvPolynomial.eval₂Hom_X']
    rfl
  rw [h1, ← RingHom.comp_apply, hτ, RingHom.comp_apply, coneStratumRestrict,
    MvPolynomial.eval₂Hom_X']
  rfl

theorem coneStratumRoots_tau_E
    {α : logConeBase x Y e N nY nE ≃+* MvPowerSeries (ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE)))}
    {ι : MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE))) →+* Ω}
    (τ : logGr x Y e N nY nE →+* Ω)
    (hτ : τ.comp (logConeMap x Y e N nY nE) = ι.comp (coneStratumRestrict a α)) (j : Fin s)
    (hj : 0 < nE j) :
    τ (Ideal.Quotient.mk _ (logVertexE x Y e N nY nE j)) = 0 := by
  have h1 : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) (logVertexE x Y e N nY nE j) =
      logConeMap x Y e N nY nE (MvPolynomial.X (Sum.inr ⟨j, hj⟩)) := by
    rw [logConeMap, MvPolynomial.eval₂Hom_X']
    rfl
  rw [h1, ← RingHom.comp_apply, hτ, RingHom.comp_apply, coneStratumRestrict,
    MvPolynomial.eval₂Hom_X']
  exact map_zero ι

theorem coneStratumRoots_tau_const (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    {φ : MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE))) →+*
        logStratum D (coneStratumFamily e nE)}
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = logStratumMk D (coneStratumFamily e nE) (Y j))
    {α : logConeBase x Y e N nY nE ≃+* MvPowerSeries (ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE)))}
    (hα : ∀ d : D, φ (MvPowerSeries.rename (⇑(Function.Embedding.inr :
        ConeStratumFree f nE ↪ Fin a ⊕ ConeStratumFree f nE))
          (α (Ideal.Quotient.mk _ d))) - logStratumMk D (coneStratumFamily e nE) d ∈
      Ideal.span (Set.range (fun i => logStratumMk D (coneStratumFamily e nE) (x i)) ∪
        Set.range (fun j => logStratumMk D (coneStratumFamily e nE) (Y j))))
    {ι : MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE))) →+* Ω}
    (τ : logGr x Y e N nY nE →+* Ω)
    (hτ : τ.comp (logConeMap x Y e N nY nE) = ι.comp (coneStratumRestrict a α)) (d : D)
    (g : MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE))))
    (hdg : logStratumMk D (coneStratumFamily e nE) d = φ g) :
    τ (Ideal.Quotient.mk _ (algebraMap D (logVertexAlgebra x Y e N nY nE) d)) =
      ι (coneStratumKillY g) := by
  have h1 : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
      (algebraMap D (logVertexAlgebra x Y e N nY nE) d) =
      logConeMap x Y e N nY nE (MvPolynomial.C (Ideal.Quotient.mk _ d)) := by
    rw [logConeMap, MvPolynomial.eval₂Hom_C, RingHom.kerLift_mk]
    rfl
  have hmem : logStratumMk D (coneStratumFamily e nE) d - φ (MvPowerSeries.rename
      (⇑(Function.Embedding.inr : ConeStratumFree f nE ↪ Fin a ⊕ ConeStratumFree f nE))
        (MvPowerSeries.killCompl (R := ResidueField (logStratum D (coneStratumFamily e nE)))
          (Function.Embedding.inr : ConeStratumFree f nE ↪ Fin a ⊕ ConeStratumFree f nE) g)) ∈
      Ideal.span (Set.range (fun i => logStratumMk D (coneStratumFamily e nE) (x i)) ∪
        Set.range (fun j => logStratumMk D (coneStratumFamily e nE) (Y j))) := by
    have h2 : logStratumMk D (coneStratumFamily e nE) d - φ (MvPowerSeries.rename
        (⇑(Function.Embedding.inr : ConeStratumFree f nE ↪ Fin a ⊕ ConeStratumFree f nE))
          (MvPowerSeries.killCompl (R := ResidueField (logStratum D (coneStratumFamily e nE)))
            (Function.Embedding.inr : ConeStratumFree f nE ↪ Fin a ⊕ ConeStratumFree f nE) g)) =
        φ (g - coneStratumKillY g) := by
      rw [hdg, map_sub]
      rfl
    rw [h2]
    have h3 := Ideal.mem_map_of_mem φ (coneStratumRoots_sub_killY_mem g)
    rw [Ideal.map_span, ← Set.range_comp] at h3
    refine Ideal.span_mono ?_ h3
    rintro _ ⟨j, rfl⟩
    exact Or.inr ⟨j, (hY j).symm⟩
  have h4 := coneStratumRoots_alpha_eq hS hα d _ hmem
  rw [h1, ← RingHom.comp_apply, hτ, RingHom.comp_apply, coneStratumRestrict,
    MvPolynomial.eval₂Hom_C]
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.toRingHom_eq_coe]
  rw [h4]
  rfl

end ConeStratumRootsTau

section ConeStratumRootsLaurent

variable {R : Type*} [CommRing R]

theorem coneStratumRoots_lm_mul (l l' : ℤ) (c c' : R) :
    (Laurent.monomial (fun _ => l) c : Laurent R 1) * Laurent.monomial (fun _ => l') c' =
      Laurent.monomial (fun _ => l + l') (c * c') := by
  rw [Laurent.monomial, Laurent.monomial, AddMonoidAlgebra.single_mul_single]
  rfl

theorem coneStratumRoots_lm_pow (l : ℤ) (c : R) (k : ℕ) :
    (Laurent.monomial (fun _ => l) c : Laurent R 1) ^ k =
      Laurent.monomial (fun _ => (k : ℤ) * l) (c ^ k) := by
  rw [Laurent.monomial, AddMonoidAlgebra.single_pow, Laurent.monomial]
  congr 1

theorem coneStratumRoots_lm_add (l : ℤ) (c c' : R) :
    (Laurent.monomial (fun _ => l) c : Laurent R 1) + Laurent.monomial (fun _ => l) c' =
      Laurent.monomial (fun _ => l) (c + c') := by
  rw [Laurent.monomial, Laurent.monomial, Laurent.monomial, AddMonoidAlgebra.single_add]

theorem coneStratumRoots_lm_zero (l : ℤ) : (Laurent.monomial (fun _ => l) (0 : R) : Laurent R 1) = 0 := by
  rw [Laurent.monomial, AddMonoidAlgebra.single_zero]

theorem coneStratumRoots_lm_prod {ι : Type*} (t : Finset ι) (l : ι → ℤ) (c : ι → R) :
    ∏ i ∈ t, (Laurent.monomial (fun _ => l i) (c i) : Laurent R 1) =
      Laurent.monomial (fun _ => ∑ i ∈ t, l i) (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Laurent.monomial]; rfl
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, ih, coneStratumRoots_lm_mul, Finset.sum_insert hj, Finset.prod_insert hj]

theorem coneStratumRoots_lm_sum {ι : Type*} (t : Finset ι) (l : ℤ) (c : ι → R) :
    ∑ i ∈ t, (Laurent.monomial (fun _ => l) (c i) : Laurent R 1) =
      Laurent.monomial (fun _ => l) (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [coneStratumRoots_lm_zero]
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, ih, coneStratumRoots_lm_add, Finset.sum_insert hj]

theorem coneStratumRoots_lm_tau : (Laurent.tau 0 : Laurent R 1) = Laurent.monomial (fun _ => 1) 1 := by
  rw [Laurent.tau]
  congr 1
  funext i
  fin_cases i
  rfl

end ConeStratumRootsLaurent

section ConeStratumRootsGood

variable [Nontrivial (logStratum D (coneStratumFamily e nE))] {Ω : Type*} [CommRing Ω]

theorem coneStratumRoots_good (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    {φ : MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE))) →+*
        logStratum D (coneStratumFamily e nE)}
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = logStratumMk D (coneStratumFamily e nE) (Y j))
    {α : logConeBase x Y e N nY nE ≃+* MvPowerSeries (ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE)))}
    (hα : ∀ d : D, φ (MvPowerSeries.rename (⇑(Function.Embedding.inr :
        ConeStratumFree f nE ↪ Fin a ⊕ ConeStratumFree f nE))
          (α (Ideal.Quotient.mk _ d))) - logStratumMk D (coneStratumFamily e nE) d ∈
      Ideal.span (Set.range (fun i => logStratumMk D (coneStratumFamily e nE) (x i)) ∪
        Set.range (fun j => logStratumMk D (coneStratumFamily e nE) (Y j))))
    {ι : MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE))) →+* Ω}
    (τ : logGr x Y e N nY nE →+* Ω)
    (hτ : τ.comp (logConeMap x Y e N nY nE) = ι.comp (coneStratumRestrict a α)) (l : ℕ)
    (g : MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE))))
    (hg : g ∈ (Centre.standard (coneStratumWeight (ConeStratumFree f nE) N nY)
      (coneStratumWeight_nonneg (ConeStratumFree f nE) N nY)).ideal (l : ℝ)) :
    ∃ (zb : logVertexAlgebra x Y e N nY nE) (d : D),
      (zb : Laurent D 1) = Laurent.monomial (fun _ => -((l * N : ℕ) : ℤ)) d ∧
      logStratumMk D (coneStratumFamily e nE) d = φ g ∧
      τ (Ideal.Quotient.mk _ zb) = ι (MonicSystem.weightedPart
        (coneStratumWeight (ConeStratumFree f nE) N nY) (l : ℝ) g) := by
  classical
  have hN : 0 < N := hS.N_pos
  set w := coneStratumWeight (ConeStratumFree f nE) N nY with hw
  let P : MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE))) → Prop := fun g =>
    ∃ (zb : logVertexAlgebra x Y e N nY nE) (d : D),
      (zb : Laurent D 1) = Laurent.monomial (fun _ => -((l * N : ℕ) : ℤ)) d ∧
      logStratumMk D (coneStratumFamily e nE) d = φ g ∧
      τ (Ideal.Quotient.mk _ zb) = ι (MonicSystem.weightedPart w (l : ℝ) g)
  have hzero : P 0 := ⟨0, 0, by rw [coneStratumRoots_lm_zero]; rfl, by simp, by
    rw [map_zero, map_zero, coneStratumRoots_weightedPart_zero, map_zero]⟩
  have hadd : ∀ g h, P g → P h → P (g + h) := by
    rintro g h ⟨zb, d, h1, h2, h3⟩ ⟨zb', d', h1', h2', h3'⟩
    refine ⟨zb + zb', d + d', ?_, ?_, ?_⟩
    · rw [Subalgebra.coe_add, h1, h1', coneStratumRoots_lm_add]
    · rw [map_add, h2, h2', map_add]
    · rw [RingHom.map_add (Ideal.Quotient.mk _) zb zb', RingHom.map_add τ, h3, h3',
        coneStratumRoots_weightedPart_add, RingHom.map_add ι]
  have hgen : ∀ (c : MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE)))) (b : Fin a ⊕ ConeStratumFree f nE →₀ ℕ),
      (l : ℝ) ≤ exponentWeight w b → P (c * familyMonomial MvPowerSeries.X b) := by
    intro c b hb
    have hsplit : familyMonomial (MvPowerSeries.X : Fin a ⊕ ConeStratumFree f nE →
        MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
          (ResidueField (logStratum D (coneStratumFamily e nE)))) b =
        (∏ j : Fin a, MvPowerSeries.X (Sum.inl j) ^ b (Sum.inl j)) *
          ∏ t : ConeStratumFree f nE, MvPowerSeries.X (Sum.inr t) ^ b (Sum.inr t) := by
      rw [familyMonomial, Fintype.prod_sum_type]
    set c' := c * ∏ t : ConeStratumFree f nE,
      (MvPowerSeries.X (Sum.inr t) : MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE)))) ^ b (Sum.inr t) with hc'
    obtain ⟨d0, hd0⟩ := Ideal.Quotient.mk_surjective (φ c')
    set B : ℕ := ∑ j, b (Sum.inl j) * nY j with hB
    have hwb : exponentWeight w b = (B : ℝ) / N := by
      rw [coneStratumRoots_exponentWeight_sum (fun t => rfl), hB, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hw, coneStratumWeight, Sum.elim_inl]
      push_cast
      ring
    have hlB : l * N ≤ B := by
      have h1 := hb
      rw [hwb, le_div_iff₀ (by exact_mod_cast hN)] at h1
      exact_mod_cast h1
    refine ⟨algebraMap D _ d0 * (∏ j, logVertexY x Y e N nY nE j ^ b (Sum.inl j)) *
      logVertexT x Y e N nY nE ^ (B - l * N), d0 * ∏ j, Y j ^ b (Sum.inl j), ?_, ?_, ?_⟩
    · have e1 : ((algebraMap D (logVertexAlgebra x Y e N nY nE) d0 : _) : Laurent D 1) =
          Laurent.monomial (fun _ => 0) d0 := rfl
      have e2 : ((∏ j, logVertexY x Y e N nY nE j ^ b (Sum.inl j) :
          logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
          Laurent.monomial (fun _ => ∑ j, (b (Sum.inl j) : ℤ) * -(nY j : ℤ))
            (∏ j, Y j ^ b (Sum.inl j)) := by
        rw [SubmonoidClass.coe_finsetProd, ← coneStratumRoots_lm_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [SubmonoidClass.coe_pow]
        exact coneStratumRoots_lm_pow _ _ _
      have e3 : ((logVertexT x Y e N nY nE ^ (B - l * N) : logVertexAlgebra x Y e N nY nE) :
          Laurent D 1) = Laurent.monomial (fun _ => ((B - l * N : ℕ) : ℤ) * 1) (1 ^ (B - l * N)) := by
        rw [SubmonoidClass.coe_pow, show ((logVertexT x Y e N nY nE : _) : Laurent D 1) =
          Laurent.tau 0 from rfl, coneStratumRoots_lm_tau, coneStratumRoots_lm_pow]
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, e1, e2, e3, coneStratumRoots_lm_mul, coneStratumRoots_lm_mul]
      simp only [one_pow, mul_one]
      congr 1
      funext _
      have hsum : ∑ j, (b (Sum.inl j) : ℤ) * -(nY j : ℤ) = -(B : ℤ) := by
        rw [hB, Nat.cast_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
      rw [hsum, Nat.cast_sub hlB]
      push_cast
      ring
    · rw [map_mul, hd0, map_prod, hsplit, hc']
      simp only [map_mul, map_prod, map_pow, hY]
      ring
    · have hT : (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}))
          (logVertexT x Y e N nY nE) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hT, map_zero, map_prod, map_prod,
        coneStratumRoots_tau_const hS hY hα τ hτ d0 c' hd0]
      simp_rw [map_pow, coneStratumRoots_tau_Y τ hτ]
      rw [familyMonomial, centreIdeal_prod_X_pow, coneStratumRoots_weightedPart_mul_monomial]
      rcases Nat.eq_zero_or_pos (B - l * N) with hp | hp
      · have hBl : B = l * N := by omega
        have hwl : (l : ℝ) - exponentWeight w b = 0 := by
          rw [hwb, hBl]
          push_cast
          field_simp
          ring
        rw [hp, pow_zero, mul_one, hwl, coneStratumRoots_weightedPart_zero_eq (fun j => by
          simp only [hw, coneStratumWeight, Sum.elim_inl]
          exact div_pos (by exact_mod_cast hS.nY_pos j) (by exact_mod_cast hN)) (fun t => rfl),
          ← centreIdeal_prod_X_pow, Fintype.prod_sum_type, hc']
        simp only [map_mul, map_prod, map_pow, coneStratumRoots_killY_X_inr]
        ring
      · have hwl : (l : ℝ) - exponentWeight w b < 0 := by
          rw [hwb, sub_neg, lt_div_iff₀ (by exact_mod_cast hN)]
          have : l * N < B := by omega
          exact_mod_cast this
        rw [zero_pow hp.ne', mul_zero, coneStratumRoots_weightedPart_of_neg
          (coneStratumWeight_nonneg (ConeStratumFree f nE) N nY) hwl, zero_mul, map_zero]
  have hg' : g ∈ Submodule.span _ {g | ∃ b, (l : ℝ) ≤ exponentWeight w b ∧
      familyMonomial (MvPowerSeries.X : Fin a ⊕ ConeStratumFree f nE →
        MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
          (ResidueField (logStratum D (coneStratumFamily e nE)))) b = g} := hg
  obtain ⟨n, cf, gs, hsum⟩ := Submodule.mem_span_set'.1 hg'
  rw [← hsum]
  refine Finset.sum_induction _ P hadd hzero fun k _ => ?_
  obtain ⟨b, hb, hbe⟩ := (gs k).2
  rw [smul_eq_mul, ← hbe]
  exact hgen (cf k) b hb

end ConeStratumRootsGood

section ConeStratumRootsAssembly

variable [Nontrivial (logStratum D (coneStratumFamily e nE))]

theorem coneStratumRoots_initial_root (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (hw1 : ∀ j, nY j ≤ N)
    {φ : MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE))) →+*
        logStratum D (coneStratumFamily e nE)}
    (hφ : IsReductionProjection (logStratum D (coneStratumFamily e nE)) φ)
    (htf : IsTorsionFreeVia (logStratum D (coneStratumFamily e nE)) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = logStratumMk D (coneStratumFamily e nE) (Y j))
    {α : logConeBase x Y e N nY nE ≃+* MvPowerSeries (ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE)))}
    (hα : ∀ d : D, φ (MvPowerSeries.rename (⇑(Function.Embedding.inr :
        ConeStratumFree f nE ↪ Fin a ⊕ ConeStratumFree f nE))
          (α (Ideal.Quotient.mk _ d))) - logStratumMk D (coneStratumFamily e nE) d ∈
      Ideal.span (Set.range (fun i => logStratumMk D (coneStratumFamily e nE) (x i)) ∪
        Set.range (fun j => logStratumMk D (coneStratumFamily e nE) (Y j))))
    {F₀ : MonicSystem (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE)))) (Fin m)}
    (hF₀ : IsCharacteristicSystem (logStratum D (coneStratumFamily e nE)) φ
      (fun i => logStratumMk D (coneStratumFamily e nE) (x i)) F₀)
    {Ω : Type*} [Field Ω]
    {ι : MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE))) →+* Ω}
    (τ : logGr x Y e N nY nE →+* Ω)
    (hτ : τ.comp (logConeMap x Y e N nY nE) = ι.comp (coneStratumRestrict a α)) (i : Fin m) :
    (((F₀.initialSystem (coneStratumWeight (ConeStratumFree f nE) N nY)).f i).map ι).IsRoot
      (τ (logConeX x Y e N nY nE i)) := by
  classical
  have hadm := coneStratum_admissible hS hw1 hφ htf hY hF₀
  set w := coneStratumWeight (ConeStratumFree f nE) N nY with hw
  set μ := F₀.deg with hμ
  have hmem : ∀ k : Fin μ, (F₀.f i).coeff k ∈ (Centre.standard w
      (coneStratumWeight_nonneg (ConeStratumFree f nE) N nY)).ideal ((μ - k : ℕ) : ℝ) := by
    intro k
    have h := hadm.2 i (μ - k) (by have := k.2; omega) (by omega)
    rwa [Pi.zero_apply, Polynomial.taylor_zero, show μ - (μ - k) = k by have := k.2; omega] at h
  choose zb d hzb hd hτz using fun k : Fin μ => coneStratumRoots_good hS hY hα τ hτ (μ - k) _ (hmem k)
  have hx' : ((logVertexX x Y e N nY nE i : logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
      Laurent.monomial (fun _ => -(N : ℤ)) (x i) := rfl
  have hterm : ∀ k : Fin μ, ((zb k * logVertexX x Y e N nY nE i ^ (k : ℕ) :
      logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
      Laurent.monomial (fun _ => -((μ * N : ℕ) : ℤ)) (d k * x i ^ (k : ℕ)) := by
    intro k
    rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow, hzb k, hx', coneStratumRoots_lm_pow, coneStratumRoots_lm_mul]
    congr 1
    funext _
    have hk := k.2
    push_cast [Nat.cast_sub hk.le]
    ring
  set z : logVertexAlgebra x Y e N nY nE := logVertexX x Y e N nY nE i ^ μ +
    ∑ k : Fin μ, zb k * logVertexX x Y e N nY nE i ^ (k : ℕ) with hzdef
  set zh : D := x i ^ μ + ∑ k : Fin μ, d k * x i ^ (k : ℕ) with hzh
  have hz : (z : Laurent D 1) = Laurent.monomial (fun _ => -((μ * N : ℕ) : ℤ)) zh := by
    have hexp : (fun _ : Fin 1 => (μ : ℤ) * -(N : ℤ)) = fun _ => -((μ * N : ℕ) : ℤ) := by
      funext _
      push_cast
      ring
    rw [hzdef, Subalgebra.coe_add, SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum,
      Finset.sum_congr rfl (fun k _ => hterm k), coneStratumRoots_lm_sum, hx', coneStratumRoots_lm_pow, hexp, coneStratumRoots_lm_add]
  have hCH : (F₀.f i).eval₂ φ (logStratumMk D (coneStratumFamily e nE) (x i)) = 0 := by
    letI := φ.toAlgebra
    have hfin : Module.Finite (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE))))
        (logStratum D (coneStratumFamily e nE)) := hφ.isProjection.finite
    have : IsDomain (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE)))) := NoZeroDivisors.to_isDomain _
    have hχ : projectionCharpoly (logStratum D (coneStratumFamily e nE)) φ
        (logStratumMk D (coneStratumFamily e nE) (x i)) =
        genericCharpoly (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
          (ResidueField (logStratum D (coneStratumFamily e nE))))
          (logStratum D (coneStratumFamily e nE)) (logStratumMk D (coneStratumFamily e nE) (x i)) := by
      unfold projectionCharpoly
      rw [dif_pos hfin]
    have h := aeval_eq_zero_of_torsionFree (fun r y hry => htf r y (by rwa [Algebra.smul_def] at hry))
      (logStratumMk D (coneStratumFamily e nE) (x i)) (F₀.f i) ((hF₀.map_eq i).trans hχ)
    rwa [Polynomial.aeval_def] at h
  have hzh0 : logStratumMk D (coneStratumFamily e nE) zh = 0 := by
    rw [← hCH, (F₀.monic i).as_sum, F₀.natDegree_eq i, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_finsetSum, ← Fin.sum_univ_eq_sum_range, hzh, map_add, map_pow, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, hd k, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  have hrad : zh ∈ (Ideal.span (Set.range (coneStratumFamily e nE))).radical := by
    rw [← Ideal.mk_ker (I := (Ideal.span (Set.range (coneStratumFamily e nE))).radical)]
    exact hzh0
  obtain ⟨k0, hk0⟩ := hrad
  obtain ⟨cs, hcs⟩ := Ideal.mem_span_range_iff_exists_fun.1 hk0
  have hzk : (z : Laurent D 1) ^ k0 ∈ Ideal.span
      ((fun j => Laurent.monomial (fun _ => (0 : ℤ)) (e j)) ''
        ((Finset.univ.filter fun j => 0 < nE j : Finset (Fin s)) : Set (Fin s))) := by
    rw [hz, coneStratumRoots_lm_pow, ← hcs, ← coneStratumRoots_lm_sum]
    refine Ideal.sum_mem _ fun j _ => ?_
    have hsplit : (Laurent.monomial (fun _ => (k0 : ℤ) * -((μ * N : ℕ) : ℤ))
        (cs j * coneStratumFamily e nE j) : Laurent D 1) =
        Laurent.monomial (fun _ => (k0 : ℤ) * -((μ * N : ℕ) : ℤ)) (cs j) *
          Laurent.monomial (fun _ => 0) (coneStratumFamily e nE j) := by
      rw [coneStratumRoots_lm_mul, add_zero]
    rw [hsplit]
    unfold coneStratumFamily
    split_ifs with hj
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, by simpa using hj, rfl⟩)
    · rw [coneStratumRoots_lm_zero, mul_zero]
      exact zero_mem _
  have h0 := coneStratumRoots_kill hS τ (fun j hj => coneStratumRoots_tau_E τ hτ j hj) z k0 hzk
  have hcomp : τ (Ideal.Quotient.mk _ z) =
      (((F₀.initialSystem w).f i).map ι).eval (τ (logConeX x Y e N nY nE i)) := by
    rw [hzdef, RingHom.map_add (Ideal.Quotient.mk _), RingHom.map_add τ, map_pow, map_pow,
      RingHom.map_finsetSum, RingHom.map_finsetSum]
    simp only [MonicSystem.initialSystem, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, hτz k, Nat.cast_sub k.2.le]
    rfl
  rw [Polynomial.IsRoot, ← hcomp]
  exact h0

theorem coneStratumRoots_roots_cone_subset (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)] (hw1 : ∀ j, nY j ≤ N)
    {F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)}
    (hF : IsLogConeSystem x Y e N nY nE F)
    {φ : MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE))) →+*
        logStratum D (coneStratumFamily e nE)}
    (hφ : IsReductionProjection (logStratum D (coneStratumFamily e nE)) φ)
    (htf : IsTorsionFreeVia (logStratum D (coneStratumFamily e nE)) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = logStratumMk D (coneStratumFamily e nE) (Y j))
    {α : logConeBase x Y e N nY nE ≃+* MvPowerSeries (ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE)))}
    (hα : ∀ d : D, φ (MvPowerSeries.rename (⇑(Function.Embedding.inr :
        ConeStratumFree f nE ↪ Fin a ⊕ ConeStratumFree f nE))
          (α (Ideal.Quotient.mk _ d))) - logStratumMk D (coneStratumFamily e nE) d ∈
      Ideal.span (Set.range (fun i => logStratumMk D (coneStratumFamily e nE) (x i)) ∪
        Set.range (fun j => logStratumMk D (coneStratumFamily e nE) (Y j))))
    {F₀ : MonicSystem (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE)))) (Fin m)}
    (hF₀ : IsCharacteristicSystem (logStratum D (coneStratumFamily e nE)) φ
      (fun i => logStratumMk D (coneStratumFamily e nE) (x i)) F₀) (i : Fin m)
    (θ : AlgebraicClosure (FractionRing (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE))))))
    (hθ : θ ∈ (((F.f i).map (coneStratumRestrict a α)).map
      (algebraMap _ (AlgebraicClosure (FractionRing (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE)))))))).roots) :
    (((F₀.initialSystem (coneStratumWeight (ConeStratumFree f nE) N nY)).f i).map
      (algebraMap _ (AlgebraicClosure (FractionRing (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE)))))))).IsRoot θ := by
  have : IsIntegrallyClosed (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) :=
    coneStratumRoots_mvPolynomial_isIntegrallyClosed α _
  have hroot : ((F.f i).map ((algebraMap _ (AlgebraicClosure (FractionRing
      (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE))))))).comp
          (coneStratumRestrict a α))).IsRoot θ := by
    rw [← Polynomial.map_map]
    exact Polynomial.isRoot_of_mem_roots hθ
  obtain ⟨τ, hτ, hτθ⟩ := coneStratumRoots_root_point hS hF _ i hroot
  rw [← hτθ]
  exact coneStratumRoots_initial_root hS hw1 hφ htf hY hα hF₀ τ hτ i

end ConeStratumRootsAssembly

theorem coneStratum_roots_cone_subset (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)]
    [Nontrivial (logStratum D (coneStratumFamily e nE))] (hw1 : ∀ j, nY j ≤ N)
    {F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)}
    (hF : IsLogConeSystem x Y e N nY nE F)
    {φ : MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE))) →+*
        logStratum D (coneStratumFamily e nE)}
    (hφ : IsReductionProjection (logStratum D (coneStratumFamily e nE)) φ)
    (htf : IsTorsionFreeVia (logStratum D (coneStratumFamily e nE)) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = logStratumMk D (coneStratumFamily e nE) (Y j))
    (hu : ∀ k, φ (MvPowerSeries.X (Sum.inr (Sum.inl k))) =
      logStratumMk D (coneStratumFamily e nE) (u k))
    (he : ∀ j : {j : Fin s // nE j = 0}, φ (MvPowerSeries.X (Sum.inr (Sum.inr j))) =
      logStratumMk D (coneStratumFamily e nE) (e j.1))
    (hsurj : Function.Surjective (MvPolynomial.eval₂Hom φ
      fun i => logStratumMk D (coneStratumFamily e nE) (x i)))
    {α : logConeBase x Y e N nY nE ≃+* MvPowerSeries (ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE)))}
    (hα : ∀ d : D, φ (MvPowerSeries.rename (⇑(Function.Embedding.inr :
        ConeStratumFree f nE ↪ Fin a ⊕ ConeStratumFree f nE))
          (α (Ideal.Quotient.mk _ d))) - logStratumMk D (coneStratumFamily e nE) d ∈
      Ideal.span (Set.range (fun i => logStratumMk D (coneStratumFamily e nE) (x i)) ∪
        Set.range (fun j => logStratumMk D (coneStratumFamily e nE) (Y j))))
    {F₀ : MonicSystem (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE)))) (Fin m)}
    (hF₀ : IsCharacteristicSystem (logStratum D (coneStratumFamily e nE)) φ
      (fun i => logStratumMk D (coneStratumFamily e nE) (x i)) F₀) (i : Fin m)
    (θ : AlgebraicClosure (FractionRing (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
      (ResidueField (logStratum D (coneStratumFamily e nE))))))
    (hθ : θ ∈ (((F.f i).map (coneStratumRestrict a α)).map
      (algebraMap _ (AlgebraicClosure (FractionRing (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE)))))))).roots) :
    (((F₀.initialSystem (coneStratumWeight (ConeStratumFree f nE) N nY)).f i).map
      (algebraMap _ (AlgebraicClosure (FractionRing (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE)))))))).IsRoot θ := by
  exact coneStratumRoots_roots_cone_subset hS hw1 hF hφ htf hY hα hF₀ i θ hθ

end ConeStratumSteps

end LargeCharacteristic.Mixed

end
