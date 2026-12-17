import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.CentreIdealFacts
import LargeCharacteristic.CentreFacts
import LargeCharacteristic.Foundations.PowerSeriesRing
import LargeCharacteristic.Foundations.GaugeACC

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries IsLocalRing

variable {σ τ k κ : Type*} [Fintype σ] [Fintype τ] [Field k] [Field κ]

theorem specParams_linearPart_mul (F G : MvPowerSeries τ κ) (hG : constantCoeff G = 0) :
    linearPart (F * G) = constantCoeff F • linearPart G := by
  have hF' : F - C (constantCoeff F) ∈ seriesMaximalIdeal τ κ :=
    mem_seriesMaximalIdeal.2 (by rw [map_sub, constantCoeff_C, sub_self])
  have hsq : (F - C (constantCoeff F)) * G ∈ seriesMaximalIdeal τ κ ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hF' (mem_seriesMaximalIdeal.2 hG)
  have ho := (le_seriesOrder_iff_mem_pow _ 2).2 hsq
  have e : F * G = C (constantCoeff F) * G + (F - C (constantCoeff F)) * G := by ring
  funext u
  have hz : coeff (Finsupp.single u 1) ((F - C (constantCoeff F)) * G) = 0 :=
    coeff_of_lt_order (lt_of_lt_of_le (by simp) ho)
  show coeff (Finsupp.single u 1) (F * G) = constantCoeff F * coeff (Finsupp.single u 1) G
  rw [e, map_add, hz, add_zero, coeff_C_mul]

theorem specParams_linearPart_C_mul (a : κ) (G : MvPowerSeries τ κ) :
    linearPart (C a * G) = a • linearPart G := by
  funext u
  show coeff (Finsupp.single u 1) (C a * G) = a * coeff (Finsupp.single u 1) G
  rw [coeff_C_mul]

theorem specParams_linearPart_eq_zero_of_mem_sq {g : MvPowerSeries τ κ}
    (hg : g ∈ seriesMaximalIdeal τ κ ^ 2) : linearPart g = 0 := by
  have ho := (le_seriesOrder_iff_mem_pow _ 2).2 hg
  funext u
  exact coeff_of_lt_order (lt_of_lt_of_le (by simp) ho)

theorem specParams_mem_sq_of_linearPart_eq_zero {g : MvPowerSeries τ κ}
    (h0 : constantCoeff g = 0) (h1 : linearPart g = 0) : g ∈ seriesMaximalIdeal τ κ ^ 2 := by
  rw [← le_seriesOrder_iff_mem_pow]
  refine nat_le_order fun d hd => ?_
  by_cases hd0 : d = 0
  · subst hd0
    simpa using h0
  · have h1' : d.degree = 1 := by
      have : d.degree ≠ 0 := by
        rwa [Ne, Finsupp.degree_eq_zero_iff]
      have : d.degree < 2 := hd
      omega
    obtain ⟨u, hu⟩ : ∃ u, d = Finsupp.single u 1 := by
      classical
      obtain ⟨u, hu⟩ : ∃ u, d u ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hd0 (Finsupp.ext hc)
      refine ⟨u, ?_⟩
      have hsum : d.degree = ∑ s, d s := Finsupp.degree_eq_sum d
      have hle : d u ≤ d.degree := by
        rw [hsum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      have hdu : d u = 1 := by omega
      ext s
      by_cases hs : s = u
      · subst hs
        simp [hdu]
      · rw [Finsupp.single_apply, if_neg (Ne.symm hs)]
        by_contra hds
        have h2 : d u + d s ≤ d.degree := by
          rw [hsum, ← Finset.sum_pair (f := fun s => d s) (Ne.symm hs)]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro x _
          exact Finset.mem_univ x
        omega
    subst hu
    exact congrFun h1 u

theorem specParams_linearSeries_mem (c : τ → κ) :
    (∑ u, C (c u) * X u : MvPowerSeries τ κ) ∈ seriesMaximalIdeal τ κ :=
  Ideal.sum_mem _ fun u _ => Ideal.mul_mem_left _ _ (X_mem_seriesMaximalIdeal u)

theorem specParams_linearPart_linearSeries (c : τ → κ) :
    linearPart (∑ u, C (c u) * X u : MvPowerSeries τ κ) = c := by
  classical
  rw [← linearPartMap_apply, map_sum]
  simp only [linearPartMap_apply, specParams_linearPart_C_mul, linearPart_X]
  funext t
  simp [Finset.sum_apply, Pi.single_apply]

theorem specParams_deriv_mem_of_mem_sq {A : Type*} [CommRing A] (I : Ideal A) (D : A →+ A)
    (hD : ∀ x y, D (x * y) = x * D y + y * D x) {z : A} (hz : z ∈ I ^ 2) : D z ∈ I := by
  rw [pow_two] at hz
  refine Submodule.mul_induction_on hz (fun x hx y hy => ?_) (fun a b ha hb => ?_)
  · rw [hD]
    exact I.add_mem (I.mul_mem_right _ hx) (I.mul_mem_right _ hy)
  · rw [map_add]
    exact I.add_mem ha hb

section Count

variable {p : ℕ}

theorem specParams_exists_gens (q : Ideal (MvPowerSeries σ k)) [q.IsPrime] :
    ∃ (r : ℕ) (H : Fin r → MvPowerSeries σ k), (r : WithBot ℕ∞) = q.height ∧ (∀ j, H j ∈ q) ∧
      ∀ a ∈ q, ∃ s ∉ q, s * a ∈ Ideal.span (Set.range H) := by
  classical
  let R := Localization.AtPrime q
  have : IsRegularRing (MvPowerSeries σ k) := mvPowerSeries_isRegularRing σ
  have hreg : IsRegularLocalRing R := inferInstance
  have hdim : ringKrullDim R = q.height := IsLocalization.AtPrime.ringKrullDim_eq_height q R
  have hspan := hreg.spanFinrank_maximalIdeal
  obtain ⟨G, hGcard, hGspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal R).fg_of_isNoetherianRing
  have hnum : ∀ g : R, ∃ h : MvPowerSeries σ k × q.primeCompl,
      IsLocalization.mk' R h.1 h.2 = g := fun g => IsLocalization.mk'_surjective q.primeCompl g
  choose num hnum using hnum
  let e := G.equivFin
  let H : Fin G.card → MvPowerSeries σ k := fun j => (num (e.symm j : R)).1
  have hGmax : ∀ g ∈ G, g ∈ maximalIdeal R := fun g hg => by
    rw [← hGspan]
    exact Submodule.subset_span hg
  have hHq : ∀ j, H j ∈ q := by
    intro j
    have hg := hGmax _ (e.symm j).2
    have h1 := hnum (e.symm j : R)
    rw [← h1] at hg
    have : algebraMap (MvPowerSeries σ k) R (H j) ∈ maximalIdeal R := by
      have h2 : algebraMap (MvPowerSeries σ k) R (H j) =
          IsLocalization.mk' R (num (e.symm j : R)).1 (num (e.symm j : R)).2 *
            algebraMap (MvPowerSeries σ k) R (num (e.symm j : R)).2 := by
        rw [IsLocalization.mk'_spec]
      rw [h2]
      exact Ideal.mul_mem_right _ _ hg
    rw [← IsLocalization.AtPrime.under_maximalIdeal R q, Ideal.mem_comap]
    exact this
  have hle : maximalIdeal R ≤ (Ideal.span (Set.range H)).map (algebraMap (MvPowerSeries σ k) R) := by
    rw [← hGspan, Ideal.span_le]
    intro g hg
    have h1 := hnum g
    let j := e ⟨g, hg⟩
    have hj : (e.symm j : R) = g := by simp [j]
    rw [← h1, IsLocalization.mk'_eq_mul_mk'_one]
    refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, ?_⟩))
    simp only [H, hj]
  refine ⟨G.card, H, ?_, hHq, fun a ha => ?_⟩
  · rw [← hdim, hGcard, ← hspan]
  · have hmem : algebraMap (MvPowerSeries σ k) R a ∈ maximalIdeal R := by
      rw [← IsLocalization.AtPrime.under_maximalIdeal R q] at ha
      exact ha
    obtain ⟨⟨x, s⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl R).1 (hle hmem)
    rw [← map_mul] at hx
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists q.primeCompl R).1 hx
    refine ⟨c * s, fun hcs => ?_, ?_⟩
    · exact (q.primeCompl.mul_mem c.2 s.2) hcs
    · have : (c : MvPowerSeries σ k) * s * a = c * x := by rw [← hc]; ring
      rw [this]
      exact Ideal.mul_mem_left _ _ x.2

theorem specParams_card_add_one_le (q : Ideal (MvPowerSeries σ k)) [q.IsPrime]
    (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1) (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθc : (seriesMaximalIdeal τ κ).comap θ = q)
    (hθs : ∀ y : MvPowerSeries τ κ, ∃ a s : MvPowerSeries σ k, s ∉ q ∧
      θ s * y - θ a ∈ seriesMaximalIdeal τ κ ^ 2) :
    Fintype.card τ + 1 ≤ Fintype.card σ := by
  classical
  obtain ⟨r, H, hr, hHq, hgen⟩ := specParams_exists_gens q
  have hh := mvPowerSeries_height_add_ringKrullDim_quotient (k := k) σ q
  rw [hq, ← hr] at hh
  have hr1 : r + 1 = Fintype.card σ := by exact_mod_cast hh
  have hmem : ∀ g ∈ q, θ g ∈ seriesMaximalIdeal τ κ := fun g hg => by
    rw [← hθc] at hg
    exact hg
  have hunit : ∀ g ∉ q, constantCoeff (θ g) ≠ 0 := fun g hg h0 =>
    hg (by rw [← hθc]; exact mem_seriesMaximalIdeal.2 h0)
  let W := Submodule.span κ (Set.range fun j => linearPart (θ (H j)))
  have hW : ∀ t : τ, linearPart (X t : MvPowerSeries τ κ) ∈ W := by
    intro t
    obtain ⟨a, s, hs, hsa⟩ := hθs (X t)
    have hXt : (X t : MvPowerSeries τ κ) ∈ seriesMaximalIdeal τ κ := X_mem_seriesMaximalIdeal t
    have ha : a ∈ q := by
      rw [← hθc, Ideal.mem_comap]
      have h1 : θ s * X t ∈ seriesMaximalIdeal τ κ := Ideal.mul_mem_left _ _ hXt
      have h2 : θ s * X t - θ a ∈ seriesMaximalIdeal τ κ :=
        Ideal.pow_le_self (by norm_num) hsa
      have := Ideal.sub_mem _ h1 h2
      simpa using this
    obtain ⟨s', hs', hs'a⟩ := hgen a ha
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hs'a
    have hdiff : θ s' * (θ s * X t - θ a) ∈ seriesMaximalIdeal τ κ ^ 2 := Ideal.mul_mem_left _ _ hsa
    have hlin := specParams_linearPart_eq_zero_of_mem_sq hdiff
    have hc' : θ (s' * a) = ∑ j, θ (c j) * θ (H j) := by
      rw [← hc, map_sum]
      simp only [map_mul]
    have e1 : θ s' * (θ s * X t - θ a) = θ (s' * s) * X t - ∑ j, θ (c j) * θ (H j) := by
      rw [← hc']
      simp only [map_mul]
      ring
    rw [e1, ← linearPartMap_apply, map_sub, map_sum] at hlin
    simp only [linearPartMap_apply] at hlin
    rw [specParams_linearPart_mul _ _ (mem_seriesMaximalIdeal.1 hXt)] at hlin
    have hsum : ∑ j, linearPart (θ (c j) * θ (H j)) ∈ W := by
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [specParams_linearPart_mul _ _ (mem_seriesMaximalIdeal.1 (hmem _ (hHq j)))]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hu := hunit (s' * s) (fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim hs' hs)
    have heq : linearPart (X t : MvPowerSeries τ κ) =
        (constantCoeff (θ (s' * s)))⁻¹ • ∑ j, linearPart (θ (c j) * θ (H j)) := by
      rw [sub_eq_zero] at hlin
      rw [← hlin, smul_smul, inv_mul_cancel₀ hu, one_smul]
    rw [heq]
    exact Submodule.smul_mem _ _ hsum
  have htop : W = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun κ τ).span_eq, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    rw [Pi.basisFun_apply, ← linearPart_X]
    exact hW t
  have hfr : Module.finrank κ W ≤ r :=
    (finrank_range_le_card (R := κ) (fun j => linearPart (θ (H j)))).trans_eq (Fintype.card_fin r)
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at hfr
  omega

end Count

section Independence

theorem specParams_mem_of_mul_sum_mem_sq {Y : σ → MvPowerSeries σ k} (hY : IsParameters Y)
    (q : Ideal (MvPowerSeries σ k)) [q.IsPrime] (P : Set σ) [Fintype P] (hP : ∀ j ∈ P, Y j ∈ q)
    (a : P → MvPowerSeries σ k) {s₀ : MvPowerSeries σ k} (hs₀ : s₀ ∉ q)
    (h : s₀ * ∑ j : P, a j * Y j ∈ q ^ 2) (i : P) : a i ∈ q := by
  classical
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable Y).1 hY
  let D : MvPowerSeries σ k →+ MvPowerSeries σ k :=
    { toFun := fun x => φ.symm (pderiv (R := k) (i : σ) (φ x))
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have hD : ∀ x y, D (x * y) = x * D y + y * D x := by
    intro x y
    simp only [D, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul,
      map_add, AlgEquiv.symm_apply_apply]
  have hDY : ∀ j : P, D (Y j) = if (j : σ) = i then 1 else 0 := by
    intro j
    simp only [D, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hφ, pderiv_X]
    by_cases hj : (j : σ) = i <;> simp [hj]
  have hsumq : ∑ j : P, a j * Y j ∈ q := Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hP j j.2)
  have h1 := specParams_deriv_mem_of_mem_sq q D hD h
  rw [hD] at h1
  have h2 : s₀ * D (∑ j : P, a j * Y j) ∈ q := by
    have := Ideal.sub_mem _ h1 (Ideal.mul_mem_right (D s₀) _ hsumq)
    simpa using this
  have h3 : D (∑ j : P, a j * Y j) = a i + ∑ j : P, Y j * D (a j) := by
    rw [map_sum]
    simp only [hD, hDY, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
    congr 1
    simp only [Subtype.coe_inj, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h4 : ∑ j : P, Y j * D (a j) ∈ q := Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hP j j.2)
  rw [h3, mul_add] at h2
  have h5 : s₀ * a i ∈ q := by
    have := Ideal.sub_mem _ h2 (Ideal.mul_mem_left _ s₀ h4)
    simpa using this
  exact ((Ideal.IsPrime.mem_or_mem inferInstance h5).resolve_left hs₀)

theorem specParams_linearIndependent (q : Ideal (MvPowerSeries σ k)) [q.IsPrime]
    (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθc : (seriesMaximalIdeal τ κ).comap θ = q)
    (hθs : ∀ y : MvPowerSeries τ κ, ∃ a s : MvPowerSeries σ k, s ∉ q ∧
      θ s * y - θ a ∈ seriesMaximalIdeal τ κ ^ 1)
    (hθk : ∀ a : MvPowerSeries σ k, θ a ∈ seriesMaximalIdeal τ κ ^ 2 → ∃ s ∉ q, s * a ∈ q ^ 2)
    {Y : σ → MvPowerSeries σ k} (hY : IsParameters Y) (P : Set σ) (hP : ∀ j ∈ P, Y j ∈ q) :
    LinearIndependent κ (fun j : P => linearPart (θ (Y j))) := by
  classical
  have hmem : ∀ g ∈ q, θ g ∈ seriesMaximalIdeal τ κ := fun g hg => by
    rw [← hθc] at hg
    exact hg
  have hunit : ∀ g ∉ q, constantCoeff (θ g) ≠ 0 := fun g hg h0 =>
    hg (by rw [← hθc]; exact mem_seriesMaximalIdeal.2 h0)
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  choose a s hs has using fun j : P => hθs (C (g j))
  let S : MvPowerSeries σ k := ∏ j, s j
  have hS : S ∉ q := by
    intro h
    obtain ⟨j, -, hj⟩ := (Ideal.IsPrime.prod_mem_iff (p := q)).1 h
    exact hs j hj
  let a' : P → MvPowerSeries σ k := fun j => a j * ∏ l ∈ Finset.univ.erase j, s l
  have ha' : ∀ j, θ S * C (g j) - θ (a' j) ∈ seriesMaximalIdeal τ κ := by
    intro j
    have e : θ S * C (g j) - θ (a' j) =
        (θ (s j) * C (g j) - θ (a j)) * θ (∏ l ∈ Finset.univ.erase j, s l) := by
      simp only [S, a', ← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ j), map_mul]
      ring
    rw [e]
    exact Ideal.mul_mem_right _ _ (by simpa using has j)
  let Z : MvPowerSeries τ κ := ∑ j, C (g j) * θ (Y j)
  have hZ : Z ∈ seriesMaximalIdeal τ κ ^ 2 := by
    refine specParams_mem_sq_of_linearPart_eq_zero ?_ ?_
    · exact mem_seriesMaximalIdeal.1
        (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hmem _ (hP j j.2)))
    · rw [← linearPartMap_apply, map_sum]
      simpa [specParams_linearPart_C_mul] using hg
  have hdiff : θ S * Z - θ (∑ j, a' j * Y j) ∈ seriesMaximalIdeal τ κ ^ 2 := by
    have e : θ S * Z - θ (∑ j, a' j * Y j) = ∑ j, (θ S * C (g j) - θ (a' j)) * θ (Y j) := by
      simp only [Z, map_sum, map_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e, pow_two]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul (ha' j) (hmem _ (hP j j.2))
  have hθa : θ (∑ j, a' j * Y j) ∈ seriesMaximalIdeal τ κ ^ 2 := by
    have := Ideal.sub_mem _ (Ideal.mul_mem_left _ (θ S) hZ) hdiff
    simpa using this
  obtain ⟨s₀, hs₀, h₀⟩ := hθk _ hθa
  have hai := specParams_mem_of_mul_sum_mem_sq hY q P hP a' hs₀ h₀ i
  have h1 : θ S * C (g i) ∈ seriesMaximalIdeal τ κ := by
    have := Ideal.add_mem _ (ha' i) (hmem _ hai)
    simpa using this
  have h2 := mem_seriesMaximalIdeal.1 h1
  rw [map_mul, constantCoeff_C] at h2
  exact (mul_eq_zero.1 h2).resolve_left (hunit S hS)

end Independence

section Converse

open Function

theorem specParams_prod_split {ι₀ κ₀ M : Type*} [Fintype ι₀] [Fintype κ₀] [CommMonoid M]
    (j : ι₀ → κ₀) (hj : Injective j) (f : κ₀ → M) [DecidablePred (· ∈ Set.range j)] :
    ∏ t, f t = (∏ s, f (j s)) * ∏ t, (if t ∈ Set.range j then 1 else f t) := by
  have h1 : ∏ s, f (j s) = ∏ t, (if t ∈ Set.range j then f t else 1) :=
    Fintype.prod_of_injective j hj _ _ (fun t ht => if_neg ht) (fun s => by simp)
  rw [h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs <;> simp

theorem specParams_exists_basis {P : Type*} [Fintype P] {ℓ : P → τ → κ}
    (hℓ : LinearIndependent κ ℓ) :
    ∃ (j : P → τ) (b : τ → τ → κ), Injective j ∧ LinearIndependent κ b ∧ ∀ s, b (j s) = ℓ s := by
  classical
  have hs : LinearIndepOn κ id (Set.range ℓ) := (linearIndepOn_id_range_iff hℓ.injective).2 hℓ
  let bE := Module.Basis.extend hs
  let E := hs.extend (Set.subset_univ (Set.range ℓ))
  have : Finite E := Module.Finite.finite_basis bE
  have : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = Fintype.card τ := by
    rw [← Module.finrank_eq_card_basis bE, Module.finrank_fintype_fun_eq_card]
  let eqv : E ≃ τ := Fintype.equivOfCardEq hcard
  have hmem : ∀ s, ℓ s ∈ E := fun s => Module.Basis.subset_extend hs ⟨s, rfl⟩
  refine ⟨fun s => eqv ⟨ℓ s, hmem s⟩, fun t => (eqv.symm t : τ → κ), ?_, ?_, ?_⟩
  · intro s s' h
    exact hℓ.injective (congrArg Subtype.val (eqv.injective h))
  · have hb : LinearIndependent κ (fun e : E => (e : τ → κ)) := by
      have := bE.linearIndependent
      rwa [Module.Basis.coe_extend] at this
    exact hb.comp eqv.symm eqv.symm.injective
  · intro s
    simp

def specParamsPick {P : Type*} (j : P → τ) (t : τ) : Option P :=
  haveI := Classical.dec
  if h : ∃ s, j s = t then some h.choose else none

theorem specParamsPick_apply {P : Type*} {j : P → τ} (hj : Injective j) (s : P) :
    specParamsPick j (j s) = some s := by
  have h : ∃ s', j s' = j s := ⟨s, rfl⟩
  unfold specParamsPick
  rw [dif_pos h]
  exact congrArg some (hj h.choose_spec)

theorem specParamsPick_eq_none {P : Type*} {j : P → τ} {t : τ} (ht : t ∉ Set.range j) :
    specParamsPick j t = none := by
  unfold specParamsPick
  rw [dif_neg]
  rintro ⟨s, rfl⟩
  exact ht ⟨s, rfl⟩

theorem specParams_nonpos_of_not_plus (v : Centre σ k) {s : σ} (hs : s ∉ v.plusIndices) :
    v.w s = 0 :=
  le_antisymm (not_lt.1 hs) (v.nonneg s)

end Converse

section ConverseMain

open Function

variable {ι : Type*}

theorem specParams_converse {N : ℕ} (F : MonicSystem (MvPowerSeries σ k) ι) (g : Gauge N)
    (hσ : Fintype.card σ + 1 ≤ N) (q : Ideal (MvPowerSeries σ k)) [q.IsPrime]
    (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1) (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθ : (seriesMaximalIdeal τ κ).comap θ = q ∧ ∀ n : ℕ,
      (∀ y : MvPowerSeries τ κ, ∃ a s : MvPowerSeries σ k, s ∉ q ∧
        θ s * y - θ a ∈ seriesMaximalIdeal τ κ ^ n) ∧
      ∀ a : MvPowerSeries σ k, (θ a ∈ seriesMaximalIdeal τ κ ^ n ↔ ∃ s ∉ q, s * a ∈ q ^ n))
    {c : ι → MvPowerSeries σ k} {v : Centre σ k} (hadm : F.Admissible c v)
    (hq' : v.plusIdeal ≤ q) :
    ∃ v₂ : Centre τ κ, (F.map θ).Admissible (fun i => θ (c i)) v₂ ∧ g.psi v₂.w = g.psi v.w ∧
      ∀ a, v₂.ideal a = (v.ideal a).map θ := by
  classical
  obtain ⟨hθc, hθn⟩ := hθ
  have hcard : Fintype.card τ + 1 ≤ Fintype.card σ :=
    specParams_card_add_one_le q hq θ hθc (hθn 2).1
  let P := v.plusIndices
  have hPq : ∀ s ∈ P, v.Y s ∈ q := fun s hs => hq' (Ideal.subset_span ⟨s, hs, rfl⟩)
  have hli := specParams_linearIndependent q θ hθc (hθn 1).1 (fun a h => ((hθn 2).2 a).1 h)
    v.isParameters P hPq
  obtain ⟨j, b, hj, hb, hbj⟩ := specParams_exists_basis hli
  have hmem : ∀ x ∈ q, θ x ∈ seriesMaximalIdeal τ κ := fun x hx => by
    rw [← hθc] at hx
    exact hx
  let Y₂ : τ → MvPowerSeries τ κ := fun t =>
    (specParamsPick j t).elim (∑ u, C (b t u) * X u) (fun s => θ (v.Y s))
  let w₂ : τ → ℝ := fun t => (specParamsPick j t).elim 0 (fun s => v.w s)
  have hY₂j : ∀ s : P, Y₂ (j s) = θ (v.Y s) := fun s => by
    simp only [Y₂, specParamsPick_apply hj, Option.elim_some]
  have hw₂j : ∀ s : P, w₂ (j s) = v.w s := fun s => by
    simp only [w₂, specParamsPick_apply hj, Option.elim_some]
  have hY₂n : ∀ t ∉ Set.range j, Y₂ t = ∑ u, C (b t u) * X u := fun t ht => by
    simp only [Y₂, specParamsPick_eq_none ht, Option.elim_none]
  have hw₂n : ∀ t ∉ Set.range j, w₂ t = 0 := fun t ht => by
    simp only [w₂, specParamsPick_eq_none ht, Option.elim_none]
  have hlin : ∀ t, linearPart (Y₂ t) = b t := by
    intro t
    by_cases ht : t ∈ Set.range j
    · obtain ⟨s, rfl⟩ := ht
      rw [hY₂j, hbj]
    · rw [hY₂n t ht, specParams_linearPart_linearSeries]
  have hY₂m : ∀ t, Y₂ t ∈ seriesMaximalIdeal τ κ := by
    intro t
    by_cases ht : t ∈ Set.range j
    · obtain ⟨s, rfl⟩ := ht
      rw [hY₂j]
      exact hmem _ (hPq s s.2)
    · rw [hY₂n t ht]
      exact specParams_linearSeries_mem _
  have hw₂nn : ∀ t, 0 ≤ w₂ t := by
    intro t
    by_cases ht : t ∈ Set.range j
    · obtain ⟨s, rfl⟩ := ht
      rw [hw₂j]
      exact v.nonneg s
    · rw [hw₂n t ht]
  have hlinY : (fun t => linearPart (Y₂ t)) = b := funext hlin
  let v₂ : Centre τ κ := ⟨Y₂, w₂, ⟨hY₂m, by rw [hlinY]; exact hb⟩, hw₂nn⟩
  have hideal : ∀ a, v₂.ideal a = (v.ideal a).map θ := by
    intro a
    apply le_antisymm
    · rw [Centre.ideal, Ideal.span_le]
      rintro _ ⟨b', hb', rfl⟩
      let bσ : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm
        (fun s => if h : s ∈ P then b' (j ⟨s, h⟩) else 0)
      have hbσ : ∀ s : P, bσ s = b' (j s) := fun s => by
        simp [bσ, s.2]
      have hbσn : ∀ s ∉ P, bσ s = 0 := fun s hs => by
        simp [bσ, hs]
      have hwt : exponentWeight v₂.w b' = exponentWeight v.w bσ := by
        unfold exponentWeight
        have h1 : ∑ t, (b' t : ℝ) * v₂.w t = ∑ s : P, (b' (j s) : ℝ) * v.w s :=
          (Fintype.sum_of_injective j hj _ _ (fun t ht => by
            show (b' t : ℝ) * w₂ t = 0
            rw [hw₂n t ht, mul_zero]) (fun s => by
            show (b' (j s) : ℝ) * v.w s = (b' (j s) : ℝ) * w₂ (j s)
            rw [hw₂j])).symm
        have h2 : ∑ s, (bσ s : ℝ) * v.w s = ∑ s : P, (b' (j s) : ℝ) * v.w s :=
          (Fintype.sum_of_injective (Subtype.val : P → σ) Subtype.val_injective _ _
            (fun s hs => by
              have : s ∉ P := fun h => hs ⟨⟨s, h⟩, rfl⟩
              rw [hbσn s this, Nat.cast_zero, zero_mul])
            (fun s => by rw [hbσ])).symm
        rw [h1, h2]
      have hmono : familyMonomial v₂.Y b' =
          θ (familyMonomial v.Y bσ) * ∏ t, (if t ∈ Set.range j then 1 else Y₂ t ^ b' t) := by
        unfold familyMonomial
        show ∏ t, Y₂ t ^ b' t = _
        rw [specParams_prod_split j hj (fun t => Y₂ t ^ b' t)]
        congr 1
        rw [specParams_prod_split (Subtype.val : P → σ) Subtype.val_injective
          (fun s => v.Y s ^ bσ s), map_mul, map_prod]
        have h4 : ∏ s : σ, (if s ∈ Set.range (Subtype.val : P → σ) then 1 else v.Y s ^ bσ s) =
            1 := by
          refine Finset.prod_eq_one fun s _ => ?_
          split_ifs with hs
          · rfl
          · have : s ∉ P := fun h => hs ⟨⟨s, h⟩, rfl⟩
            rw [hbσn s this, pow_zero]
        rw [h4, map_one, mul_one]
        refine Finset.prod_congr rfl fun s _ => ?_
        rw [map_pow, hY₂j, hbσ]
      rw [hmono]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _
        (v.familyMonomial_mem_ideal (by rw [← hwt]; exact hb')))
    · rw [Centre.ideal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨bσ, hbσ, rfl⟩, rfl⟩
      let b' : τ →₀ ℕ := Finsupp.equivFunOnFinite.symm
        (fun t => (specParamsPick j t).elim 0 (fun s => bσ s))
      have hb'j : ∀ s : P, b' (j s) = bσ s := fun s => by
        simp [b', specParamsPick_apply hj]
      have hb'n : ∀ t ∉ Set.range j, b' t = 0 := fun t ht => by
        simp [b', specParamsPick_eq_none ht]
      have hwt : exponentWeight v₂.w b' = exponentWeight v.w bσ := by
        unfold exponentWeight
        have h1 : ∑ t, (b' t : ℝ) * v₂.w t = ∑ s : P, (bσ s : ℝ) * v.w s :=
          (Fintype.sum_of_injective j hj _ _ (fun t ht => by
            show (b' t : ℝ) * w₂ t = 0
            rw [hw₂n t ht, mul_zero]) (fun s => by
            show (bσ s : ℝ) * v.w s = (b' (j s) : ℝ) * w₂ (j s)
            rw [hw₂j, hb'j])).symm
        have h2 : ∑ s, (bσ s : ℝ) * v.w s = ∑ s : P, (bσ s : ℝ) * v.w s :=
          (Fintype.sum_of_injective (Subtype.val : P → σ) Subtype.val_injective _ _
            (fun s hs => by
              have : s ∉ P := fun h => hs ⟨⟨s, h⟩, rfl⟩
              rw [specParams_nonpos_of_not_plus v this, mul_zero])
            (fun s => rfl)).symm
        rw [h1, h2]
      have hmono : θ (familyMonomial v.Y bσ) = familyMonomial v₂.Y b' *
          θ (∏ s : σ, (if s ∈ Set.range (Subtype.val : P → σ) then 1 else v.Y s ^ bσ s)) := by
        unfold familyMonomial
        rw [specParams_prod_split (Subtype.val : P → σ) Subtype.val_injective
          (fun s => v.Y s ^ bσ s), map_mul]
        congr 1
        show _ = ∏ t, Y₂ t ^ b' t
        rw [specParams_prod_split j hj (fun t => Y₂ t ^ b' t)]
        have h4 : ∏ t, (if t ∈ Set.range j then 1 else Y₂ t ^ b' t) = 1 := by
          refine Finset.prod_eq_one fun t _ => ?_
          split_ifs with ht
          · rfl
          · rw [hb'n t ht, pow_zero]
        rw [h4, mul_one, map_prod]
        refine Finset.prod_congr rfl fun s _ => ?_
        rw [map_pow, hY₂j, hb'j]
      rw [hmono]
      exact Ideal.mul_mem_right _ _ (v₂.familyMonomial_mem_ideal (by rw [hwt]; exact hbσ))
  refine ⟨v₂, ⟨fun t => ?_, fun i l hl1 hl => ?_⟩, ?_, hideal⟩
  · by_cases ht : t ∈ Set.range j
    · obtain ⟨s, rfl⟩ := ht
      show w₂ (j s) ≤ 1
      rw [hw₂j]
      exact hadm.1 s
    · show w₂ t ≤ 1
      rw [hw₂n t ht]
      exact zero_le_one
  · simp only [MonicSystem.map_f, MonicSystem.map_deg] at hl ⊢
    rw [← Polynomial.map_taylor, Polynomial.coeff_map, hideal]
    exact Ideal.mem_map_of_mem _ (hadm.2 i l hl1 hl)
  · have hP0 : ∀ s : σ, s ∉ P → v.w s = 0 := fun s hs => specParams_nonpos_of_not_plus v hs
    have hN1 : Fintype.card σ ≤ N := by omega
    have hN2 : Fintype.card τ ≤ N := by omega
    have hσsplit : g.psi v.w = g.psi (fun s : P => v.w s) := by
      rw [← g.psi_comp_equiv (Equiv.sumCompl (fun s => s ∈ P)) v.w]
      have e : v.w ∘ (Equiv.sumCompl (fun s => s ∈ P)) =
          Sum.elim (fun s : P => v.w s) (0 : {s // ¬ s ∈ P} → ℝ) := by
        funext x
        rcases x with x | x
        · rfl
        · simp [hP0 x.1 x.2]
      rw [e, g.psi_sum_elim_zero (fun s => v.nonneg _)]
      rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl (fun s => s ∈ P))]
      exact hN1
    have hτsplit : g.psi w₂ = g.psi (fun t : Set.range j => w₂ t) := by
      rw [← g.psi_comp_equiv (Equiv.sumCompl (fun t => t ∈ Set.range j)) w₂]
      have e : w₂ ∘ (Equiv.sumCompl (fun t => t ∈ Set.range j)) =
          Sum.elim (fun t : Set.range j => w₂ t) (0 : {t // ¬ t ∈ Set.range j} → ℝ) := by
        funext x
        rcases x with x | x
        · rfl
        · simp [hw₂n x.1 x.2]
      rw [e, g.psi_sum_elim_zero (fun t => hw₂nn _)]
      rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl (fun t => t ∈ Set.range j))]
      exact hN2
    have hR : (fun t : Set.range j => w₂ t) ∘ (Equiv.ofInjective j hj) = fun s : P => v.w s := by
      funext s
      simp [hw₂j]
    show g.psi w₂ = g.psi v.w
    rw [hσsplit, hτsplit, ← hR, g.psi_comp_equiv]

end ConverseMain

end LargeCharacteristic
