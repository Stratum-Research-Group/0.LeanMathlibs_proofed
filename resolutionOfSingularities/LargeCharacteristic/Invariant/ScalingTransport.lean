import LargeCharacteristic.Invariant.ReductionLemma
import LargeCharacteristic.Invariant.ScalingCoefficients
import LargeCharacteristic.CentreIdealFacts
import LargeCharacteristic.Foundations.CentreIdeals

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open LimitLemma

universe u

variable {p : ℕ} {k : Type u} [Field k] {n : ℕ} {ι : Type*}

abbrev scalingUnif (k : Type u) [Field k] : LaurentSeries k :=
  HahnSeries.single 1 1

def scalingSi (d : Fin n → ℕ) :
    MvPowerSeries (Fin n) (LaurentSeries k) →+* MvPowerSeries (Fin n) (LaurentSeries k) :=
  MvPowerSeries.rescale (fun s => scalingUnif k ^ d s)

def scalingEmb : MvPowerSeries (Fin n) k →+* MvPowerSeries (Fin n) (LaurentSeries k) :=
  MvPowerSeries.map (algebraMap k (LaurentSeries k))

theorem scaling_isParameters_si (d : Fin n → ℕ) {Y : Fin n → MvPowerSeries (Fin n) k}
    (hY : IsParameters Y) : IsParameters (fun s => scalingSi d (scalingEmb (Y s))) := by
  exact scalingCoefficients_isParameters (algebraMap k (LaurentSeries k)) _
    (fun _ => pow_ne_zero _ (HahnSeries.single_ne_zero one_ne_zero)) hY

def scalingCentre (d : Fin n → ℕ) (v : Centre (Fin n) k) : Centre (Fin n) (LaurentSeries k) :=
  ⟨fun s => scalingSi d (scalingEmb (v.Y s)), v.w, scaling_isParameters_si d v.isParameters,
    v.nonneg⟩

abbrev scalingSetting (p : ℕ) (k : Type u) [Field k] [CharP k p] [IsSepClosed k]
    (C : Centre (Fin n) (LaurentSeries k)) : Setting.{u} p n where
  k := k
  K' := LaurentSeries k
  xi := 0
  xi_isIntegral := fun _ => isIntegral_zero
  xi_nonunit := fun _ y _ => by simp
  centre := C

def scalingLiftCoeff (d : Fin n → ℕ) (j : ℕ) (a : MvPowerSeries (Fin n) k) :
    MvPowerSeries (Fin n) (PowerSeries k) :=
  fun b => PowerSeries.monomial (∑ s, b s * d s - j) (MvPowerSeries.coeff b a)

def scalingLift (F : MonicSystem (MvPowerSeries (Fin n) k) ι) (d : Fin n → ℕ) (N : ℕ) :
    MonicSystem (MvPowerSeries (Fin n) (PowerSeries k)) ι where
  deg := F.deg
  f i := Polynomial.X ^ F.deg + ∑ m : Fin F.deg,
    Polynomial.C (scalingLiftCoeff d (N * (F.deg - (m : ℕ))) ((F.f i).coeff m)) *
      Polynomial.X ^ (m : ℕ)
  monic _ := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  natDegree_eq _ := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt _
  deg_pos := F.deg_pos

def scalingRho (d : Fin n → ℕ) (t : k) (g : MvPowerSeries (Fin n) k) : MvPowerSeries (Fin n) k :=
  fun b => t ^ (∑ s, b s * d s) * MvPowerSeries.coeff b g

variable [CharP k p] [IsSepClosed k]

theorem scaling_io_eq (C : Centre (Fin n) (LaurentSeries k)) :
    (scalingSetting p k C).io = MvPowerSeries.map (algebraMap (PowerSeries k) (LaurentSeries k)) := by
  exact scalingCoefficients_io_eq _ (fun _ => rfl)

theorem scaling_unif_eq : scalingUnif k = algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X := by
  exact scalingCoefficients_single_one k

theorem scaling_liftCoeff_io_red (C : Centre (Fin n) (LaurentSeries k)) (w : Fin n → ℝ)
    (hw : ∀ s, 0 ≤ w s) (d : Fin n → ℕ) (N : ℕ) (hN : 0 < N) (hd : ∀ s, (N : ℝ) * w s = d s)
    (j : ℕ) {a : MvPowerSeries (Fin n) k} (ha : a ∈ (Centre.standard w hw).ideal ((j : ℝ) / N)) :
    (scalingSetting p k C).io (scalingLiftCoeff d j a) =
        MvPowerSeries.C ((scalingUnif k ^ j)⁻¹) * scalingSi d (scalingEmb a) ∧
      (scalingSetting p k C).red (scalingLiftCoeff d j a) = weightedPart w ((j : ℝ) / N) a := by
  have hj := scalingCoefficients_le_of_mem w hw d N hN hd j ha
  refine ⟨?_, scalingCoefficients_lift_red w d N hN hd j a hj _ fun _ => rfl⟩
  rw [scaling_io_eq]
  exact scalingCoefficients_lift_map d j a hj _ fun _ => rfl

theorem scaling_si_mem_ideal (d : Fin n → ℕ) (v : Centre (Fin n) k) {r : ℝ}
    {a : MvPowerSeries (Fin n) k} (ha : a ∈ v.ideal r) :
    scalingSi d (scalingEmb a) ∈ (scalingCentre d v).ideal r := by
  exact scalingCoefficients_map_mem_ideal ((scalingSi d).comp scalingEmb) v (scalingCentre d v) rfl
    rfl ha

private theorem scalingLift_ext' {V : Type*} [CommRing V] {G H : MonicSystem V ι}
    (hd : G.deg = H.deg) (hf : G.f = H.f) : G = H := by
  cases G
  cases H
  cases hd
  cases hf
  rfl

private theorem scalingLift_index_eq (μ N : ℕ) (hN : 0 < N) (m : ℕ) (hm : m < μ) :
    (((N * (μ - m) : ℕ) : ℝ) / N) = (μ : ℝ) - (m : ℕ) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ hN', Nat.cast_sub hm.le]

private theorem scalingLift_coeff_mem (F : MonicSystem (MvPowerSeries (Fin n) k) ι) (w : Fin n → ℝ)
    (hw : ∀ s, 0 ≤ w s) (N : ℕ) (hN : 0 < N) (h0 : F.Admissible 0 (Centre.standard w hw))
    (i : ι) (m : Fin F.deg) :
    (F.f i).coeff m ∈ (Centre.standard w hw).ideal (((N * (F.deg - (m : ℕ)) : ℕ) : ℝ) / N) := by
  have hm := m.isLt
  have h := h0.2 i (F.deg - m) (by omega) (by omega)
  rw [show F.deg - (F.deg - (m : ℕ)) = m by omega] at h
  simp only [Pi.zero_apply, Polynomial.taylor_zero] at h
  rw [scalingLift_index_eq F.deg N hN m hm]
  rwa [Nat.cast_sub hm.le] at h

private theorem scalingLift_poly_coeff {R : Type*} [CommRing R] (μ : ℕ) (g : Fin μ → R) (m : ℕ) :
    (Polynomial.X ^ μ + ∑ m' : Fin μ, Polynomial.C (g m') * Polynomial.X ^ (m' : ℕ)).coeff m =
      if h : m < μ then g ⟨m, h⟩ else if m = μ then 1 else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : m < μ
  · rw [dif_pos h, if_neg (by omega), zero_add, Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb
      exact if_neg fun e => hb (Fin.ext e.symm)
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · rw [dif_neg h, Finset.sum_eq_zero, add_zero]
    intro x _
    exact if_neg (by have := x.isLt; omega)

private theorem scalingLift_initialSystem_isWeierstrass (F : MonicSystem (MvPowerSeries (Fin n) k) ι)
    (w : Fin n → ℝ) : (F.initialSystem w).IsWeierstrass := by
  intro i
  simp only [initialSystem, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
  rw [Finset.sum_eq_zero, add_zero]
  intro m _
  have hm : ((m : ℕ) : ℝ) < F.deg := by exact_mod_cast m.isLt
  have hz : MvPowerSeries.constantCoeff
      (weightedPart w ((F.deg : ℝ) - (m : ℕ)) ((F.f i).coeff m)) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change (if exponentWeight w 0 = _ then _ else _) = 0
    rw [exponentWeight_zero, if_neg]
    intro h
    linarith
  rw [hz, map_zero, zero_mul]

private theorem scalingTransport_inv_pow_mul_pow {K : Type*} [Field K] {x : K} (hx : x ≠ 0) {a b : ℕ}
    (h : b ≤ a) : x⁻¹ ^ a * x ^ b = (x ^ (a - b))⁻¹ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, _root_.inv_pow, pow_add]
  field_simp

private theorem scalingTransport_taylor {R : Type*} [CommRing R] (a u u' c : R) (huu : u' * u = 1)
    (Q : Polynomial R) :
    Polynomial.taylor (u * c) (Polynomial.C a * Q.comp (Polynomial.C u' * Polynomial.X)) =
      Polynomial.C a * (Polynomial.taylor c Q).comp (Polynomial.C u' * Polynomial.X) := by
  rw [Polynomial.taylor_mul, Polynomial.taylor_C, Polynomial.taylor_apply, Polynomial.taylor_apply,
    Polynomial.comp_assoc, Polynomial.comp_assoc]
  have e : (Polynomial.C u' * Polynomial.X).comp (Polynomial.X + Polynomial.C (u * c)) =
      (Polynomial.X + Polynomial.C c).comp (Polynomial.C u' * Polynomial.X) := by
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, Polynomial.add_comp]
    rw [mul_add, ← Polynomial.C_mul, ← mul_assoc, huu, one_mul]
  rw [e]

theorem scaling_lift_red (F : MonicSystem (MvPowerSeries (Fin n) k) ι) (C : Centre (Fin n) (LaurentSeries k))
    (w : Fin n → ℝ) (hw : ∀ s, 0 ≤ w s) (d : Fin n → ℕ) (N : ℕ) (hN : 0 < N)
    (hd : ∀ s, (N : ℝ) * w s = d s) (h0 : F.Admissible 0 (Centre.standard w hw)) :
    (scalingLift F d N).map (scalingSetting p k C).red = F.initialSystem w ∧
      ((scalingLift F d N).map (scalingSetting p k C).red).IsWeierstrass := by
  have h1 : (scalingLift F d N).map (scalingSetting p k C).red = F.initialSystem w := by
    refine scalingLift_ext' rfl ?_
    funext i
    simp only [map_f, scalingLift, initialSystem, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
    refine congrArg (Polynomial.X ^ F.deg + ·) (Finset.sum_congr rfl fun m _ => ?_)
    rw [(scaling_liftCoeff_io_red (p := p) C w hw d N hN hd _
      (scalingLift_coeff_mem F w hw N hN h0 i m)).2, scalingLift_index_eq F.deg N hN m m.isLt]
  exact ⟨h1, (congrArg IsWeierstrass h1).mpr (scalingLift_initialSystem_isWeierstrass F w)⟩

theorem scaling_transport_admissible (F : MonicSystem (MvPowerSeries (Fin n) k) ι) (w : Fin n → ℝ)
    (hw : ∀ s, 0 ≤ w s) (d : Fin n → ℕ) (N : ℕ) (hN : 0 < N) (hd : ∀ s, (N : ℝ) * w s = d s)
    (h0 : F.Admissible 0 (Centre.standard w hw)) {c : ι → MvPowerSeries (Fin n) k}
    {v : Centre (Fin n) k} (h : F.Admissible c v) :
    ((scalingLift F d N).map (scalingSetting p k (scalingCentre d v)).io).Admissible
      (fun i => MvPowerSeries.C ((scalingUnif k ^ N)⁻¹) * scalingSi d (scalingEmb (c i)))
      (scalingCentre d v) := by
  have ht : (scalingUnif k ^ N : LaurentSeries k) ≠ 0 :=
    pow_ne_zero _ (HahnSeries.single_ne_zero one_ne_zero)
  have hcoeff : ∀ i m,
      (((scalingLift F d N).map (scalingSetting p k (scalingCentre d v)).io).f i).coeff m =
        MvPowerSeries.C ((scalingUnif k ^ N)⁻¹ ^ F.deg * (scalingUnif k ^ N) ^ m) *
          scalingSi d (scalingEmb ((F.f i).coeff m)) := by
    intro i m
    rw [map_f, Polynomial.coeff_map]
    dsimp only [scalingLift]
    rw [scalingLift_poly_coeff F.deg
      (fun m' : Fin F.deg => scalingLiftCoeff d (N * (F.deg - (m' : ℕ))) ((F.f i).coeff m'))]
    split_ifs with h1 h2
    · rw [(scaling_liftCoeff_io_red (p := p) (scalingCentre d v) w hw d N hN hd _
        (scalingLift_coeff_mem F w hw N hN h0 i ⟨m, h1⟩)).1,
        scalingTransport_inv_pow_mul_pow ht h1.le, ← pow_mul]
    · subst h2
      have hl := (F.monic i).coeff_natDegree
      rw [F.natDegree_eq i] at hl
      rw [scalingTransport_inv_pow_mul_pow ht le_rfl, Nat.sub_self, pow_zero, inv_one, hl,
        map_one, map_one, map_one, map_one, one_mul]
    · have hlt : (F.f i).natDegree < m := by rw [F.natDegree_eq i]; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero, map_zero, map_zero, mul_zero]
  have hpoly : ∀ i,
      ((scalingLift F d N).map (scalingSetting p k (scalingCentre d v)).io).f i =
        Polynomial.C (MvPowerSeries.C ((scalingUnif k ^ N)⁻¹ ^ F.deg)) *
          ((F.f i).map ((scalingSi d).comp scalingEmb)).comp
            (Polynomial.C (MvPowerSeries.C (scalingUnif k ^ N)) * Polynomial.X) := by
    intro i
    apply Polynomial.ext
    intro m
    rw [hcoeff, Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_map,
      RingHom.comp_apply, map_mul MvPowerSeries.C, map_pow MvPowerSeries.C (scalingUnif k ^ N) m]
    ring
  have huu : (MvPowerSeries.C (scalingUnif k ^ N) : MvPowerSeries (Fin n) (LaurentSeries k)) *
      MvPowerSeries.C ((scalingUnif k ^ N)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ht, map_one]
  refine ⟨h.1, fun i l hl hlμ => ?_⟩
  change (Polynomial.taylor _ _).coeff (F.deg - l) ∈ _
  rw [hpoly i, scalingTransport_taylor _ _ _ _ huu, Polynomial.coeff_C_mul,
    Polynomial.comp_C_mul_X_coeff,
    show scalingSi d (scalingEmb (c i)) = ((scalingSi d).comp scalingEmb) (c i) from rfl,
    ← Polynomial.map_taylor, Polynomial.coeff_map, RingHom.comp_apply]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (scaling_si_mem_ideal d v (h.2 i l hl hlμ)))

private def scalingStablePsEquiv (u : k) (hu : u ≠ 0) : PowerSeries k ≃+* PowerSeries k :=
  RingEquiv.ofRingHom (PowerSeries.rescale u) (PowerSeries.rescale u⁻¹)
    (by rw [← PowerSeries.rescale_mul, inv_mul_cancel₀ hu, PowerSeries.rescale_one])
    (by rw [← PowerSeries.rescale_mul, mul_inv_cancel₀ hu, PowerSeries.rescale_one])

private def scalingStableLaurent (u : k) (hu : u ≠ 0) : LaurentSeries k →+* LaurentSeries k :=
  (IsFractionRing.ringEquivOfRingEquiv (K := LaurentSeries k) (L := LaurentSeries k)
    (scalingStablePsEquiv u hu)).toRingHom

private theorem scalingStableLaurent_algebraMap (u : k) (hu : u ≠ 0) (f : PowerSeries k) :
    scalingStableLaurent u hu (algebraMap (PowerSeries k) (LaurentSeries k) f) =
      algebraMap (PowerSeries k) (LaurentSeries k) (PowerSeries.rescale u f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ f

private theorem scalingStable_algebraMap_C (c : k) :
    algebraMap (PowerSeries k) (LaurentSeries k) (PowerSeries.C c) =
      algebraMap k (LaurentSeries k) c := by
  rw [LaurentSeries.algebraMap_apply, ← HahnSeries.ofPowerSeries_C]
  rfl

private theorem scalingStable_unif : scalingUnif k =
    algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X := by
  rw [scalingUnif, ← HahnSeries.ofPowerSeries_X]
  rfl

private theorem scalingStable_rescale_C (u c : k) :
    PowerSeries.rescale u (PowerSeries.C c) = PowerSeries.C c := by
  ext m
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

private theorem scalingStableLaurent_const (u : k) (hu : u ≠ 0) (c : k) :
    scalingStableLaurent u hu (algebraMap k (LaurentSeries k) c) = algebraMap k (LaurentSeries k) c := by
  rw [← scalingStable_algebraMap_C, scalingStableLaurent_algebraMap, scalingStable_rescale_C]

private theorem scalingStableLaurent_unif (u : k) (hu : u ≠ 0) :
    scalingStableLaurent u hu (scalingUnif k) = algebraMap k (LaurentSeries k) u * scalingUnif k := by
  rw [scalingStable_unif, scalingStableLaurent_algebraMap, PowerSeries.rescale_X, map_mul,
    scalingStable_algebraMap_C]

private theorem scalingStable_prod {R : Type*} [CommMonoid R] (b : Fin n →₀ ℕ) (d : Fin n → ℕ)
    (x : R) : (b.prod fun s m => (x ^ d s) ^ m) = x ^ (∑ s, b s * d s) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  exact congrArg _ (Finset.sum_congr rfl fun s _ => mul_comm _ _)

private def scalingStablePsi (d : Fin n → ℕ) (t : k) (ht : t ≠ 0) :
    MvPowerSeries (Fin n) (LaurentSeries k) →+* MvPowerSeries (Fin n) (LaurentSeries k) :=
  (MvPowerSeries.rescale fun s => algebraMap k (LaurentSeries k) t ^ d s).comp
    (MvPowerSeries.map (scalingStableLaurent t⁻¹ (inv_ne_zero ht)))

private def scalingStablePhi (d : Fin n → ℕ) (t : k) :
    MvPowerSeries (Fin n) (PowerSeries k) →+* MvPowerSeries (Fin n) (PowerSeries k) :=
  (MvPowerSeries.rescale fun s => PowerSeries.C t ^ d s).comp
    (MvPowerSeries.map (PowerSeries.rescale t⁻¹))

private theorem scalingStablePsi_fix (d : Fin n → ℕ) (t : k) (ht : t ≠ 0)
    (g : MvPowerSeries (Fin n) k) :
    scalingStablePsi d t ht (scalingSi d (scalingEmb g)) = scalingSi d (scalingEmb g) := by
  ext b
  simp only [scalingStablePsi, scalingSi, scalingEmb, RingHom.coe_comp, Function.comp_apply,
    MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_map, scalingStable_prod, map_mul, map_pow,
    scalingStableLaurent_unif, scalingStableLaurent_const]
  rw [mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, ← map_mul, mul_inv_cancel₀ ht, map_one,
    one_pow, one_mul]

private theorem scalingStablePsi_C (d : Fin n → ℕ) (t : k) (ht : t ≠ 0) (x : LaurentSeries k) :
    scalingStablePsi d t ht (MvPowerSeries.C x) =
      MvPowerSeries.C (scalingStableLaurent t⁻¹ (inv_ne_zero ht) x) := by
  ext b
  simp only [scalingStablePsi, RingHom.coe_comp, Function.comp_apply, MvPowerSeries.map_C,
    MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C]
  split_ifs with h
  · subst h
    simp
  · rw [mul_zero]

private theorem scalingStablePsi_mem (d : Fin n → ℕ) (t : k) (ht : t ≠ 0) (v : Centre (Fin n) k)
    {a : ℝ} {x : MvPowerSeries (Fin n) (LaurentSeries k)} (hx : x ∈ (scalingCentre d v).ideal a) :
    scalingStablePsi d t ht x ∈ (scalingCentre d v).ideal a := by
  have h : Ideal.map (scalingStablePsi d t ht) ((scalingCentre d v).ideal a) ≤
      (scalingCentre d v).ideal a := by
    rw [Centre.ideal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    have hfix : scalingStablePsi d t ht (familyMonomial (scalingCentre d v).Y b) =
        familyMonomial (scalingCentre d v).Y b := by
      simp only [familyMonomial, map_prod, map_pow]
      exact Finset.prod_congr rfl fun s _ => by
        rw [show (scalingCentre d v).Y s = scalingSi d (scalingEmb (v.Y s)) from rfl,
          scalingStablePsi_fix]
    rw [SetLike.mem_coe, hfix]
    exact Ideal.subset_span ⟨b, hb, rfl⟩
  exact h (Ideal.mem_map_of_mem _ hx)

private theorem scalingStable_io_phi (d : Fin n → ℕ) (t : k) (ht : t ≠ 0)
    (g : MvPowerSeries (Fin n) (PowerSeries k)) :
    MvPowerSeries.map (algebraMap (PowerSeries k) (LaurentSeries k)) (scalingStablePhi d t g) =
      scalingStablePsi d t ht (MvPowerSeries.map (algebraMap (PowerSeries k) (LaurentSeries k)) g) := by
  ext b
  simp only [scalingStablePsi, scalingStablePhi, RingHom.coe_comp, Function.comp_apply,
    MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_map, scalingStable_prod, map_mul, map_pow,
    scalingStableLaurent_algebraMap, scalingStable_algebraMap_C]

private theorem scalingStable_constantCoeff_rescale (u : k) (f : PowerSeries k) :
    PowerSeries.constantCoeff (PowerSeries.rescale u f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem scalingStable_red_phi (d : Fin n → ℕ) (t : k) :
    (MvPowerSeries.map (PowerSeries.constantCoeff (R := k))).comp (scalingStablePhi d t) =
      (MvPowerSeries.rescale fun s => t ^ d s).comp
        (MvPowerSeries.map (PowerSeries.constantCoeff (R := k))) := by
  ext g b
  simp only [scalingStablePhi, RingHom.coe_comp, Function.comp_apply,
    MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_map, scalingStable_prod, map_mul, map_pow,
    PowerSeries.constantCoeff_C, scalingStable_constantCoeff_rescale]

private theorem scalingStable_rho_eq (d : Fin n → ℕ) (t : k) (g : MvPowerSeries (Fin n) k) :
    scalingRho d t g = MvPowerSeries.rescale (fun s => t ^ d s) g := by
  ext b
  rw [MvPowerSeries.coeff_rescale, scalingStable_prod]
  rfl

theorem scaling_limit_stable (d : Fin n → ℕ) (N : ℕ) (v : Centre (Fin n) k)
    (c : ι → MvPowerSeries (Fin n) k) (Xc : Fin n → (scalingSetting p k (scalingCentre d v)).Lam)
    (hX : (scalingSetting p k (scalingCentre d v)).IsCoordinates Xc)
    (hev : ∀ s, 0 < v.w s → (scalingSetting p k (scalingCentre d v)).ev (Xc s) = 0)
    (C' : Centre (Fin n) (LaurentSeries k))
    (hY : C'.Y = (scalingSetting p k (scalingCentre d v)).recentred Xc) (hCw : C'.w = v.w)
    (hE : (scalingCentre d v).Equiv C') (ĉ : ι → (scalingSetting p k (scalingCentre d v)).Lam)
    (hĉ : ∀ i, (scalingSetting p k (scalingCentre d v)).io (ĉ i) -
      MvPowerSeries.C ((scalingUnif k ^ N)⁻¹) * scalingSi d (scalingEmb (c i)) ∈
        (scalingCentre d v).ideal 1)
    (V : Centre (Fin n) k) (hVY : V.Y = fun s => (scalingSetting p k (scalingCentre d v)).red (Xc s))
    (hVw : V.w = v.w) :
    ∀ t : k, t ≠ 0 →
      (∀ (a : ℝ), ∀ g ∈ V.ideal a, scalingRho d t g ∈ V.ideal a) ∧
      ∀ i, scalingRho d t ((scalingSetting p k (scalingCentre d v)).red (ĉ i)) -
          t ^ N • (scalingSetting p k (scalingCentre d v)).red (ĉ i) ∈ V.ideal 1 := by
  intro t ht
  have hio : (scalingSetting p k (scalingCentre d v)).io =
      MvPowerSeries.map (algebraMap (PowerSeries k) (LaurentSeries k)) := scaling_io_eq _
  have hFbar : ∀ a, (scalingSetting p k (scalingCentre d v)).Fbar a = V.ideal a := fun a =>
    Setting.Fbar_eq_of_goodReduction (scalingSetting p k (scalingCentre d v)) hX hev C' hY hCw hE
      V hVY hVw a
  have hL : ∀ a, ∀ g ∈ (scalingSetting p k (scalingCentre d v)).idealL a,
      scalingStablePhi d t g ∈ (scalingSetting p k (scalingCentre d v)).idealL a := by
    intro a g hg
    change (scalingSetting p k (scalingCentre d v)).io (scalingStablePhi d t g) ∈
      (scalingCentre d v).ideal a
    rw [hio, scalingStable_io_phi d t ht]
    rw [← hio]
    exact scalingStablePsi_mem d t ht v hg
  have hred : (scalingSetting p k (scalingCentre d v)).red =
      MvPowerSeries.map (PowerSeries.constantCoeff (R := k)) := rfl
  refine ⟨fun a g hg => ?_, fun i => ?_⟩
  · rw [← hFbar] at hg ⊢
    rw [scalingStable_rho_eq]
    have hmap : Ideal.map (MvPowerSeries.rescale fun s => t ^ d s)
        ((scalingSetting p k (scalingCentre d v)).Fbar a) ≤
          (scalingSetting p k (scalingCentre d v)).Fbar a := by
      rw [Setting.Fbar, Ideal.map_map, hred, ← scalingStable_red_phi, ← Ideal.map_map, ← hred]
      exact Ideal.map_mono (Ideal.map_le_iff_le_comap.2 fun g hg => hL a g hg)
    exact hmap (Ideal.mem_map_of_mem _ hg)
  · have h1 := hĉ i
    have h2 := scalingStablePsi_mem d t ht v h1
    have h3 := Ideal.mul_mem_left _ (MvPowerSeries.C (algebraMap k (LaurentSeries k) t ^ N)) h1
    have key : scalingStablePhi d t (ĉ i) - MvPowerSeries.C (PowerSeries.C t ^ N) * ĉ i ∈
        (scalingSetting p k (scalingCentre d v)).idealL 1 := by
      change (scalingSetting p k (scalingCentre d v)).io _ ∈ (scalingCentre d v).ideal 1
      have h4 := Ideal.sub_mem _ h2 h3
      convert h4 using 1
      have hK : (scalingStableLaurent t⁻¹ (inv_ne_zero ht) (scalingUnif k ^ N))⁻¹ =
          algebraMap k (LaurentSeries k) t ^ N * (scalingUnif k ^ N)⁻¹ := by
        rw [map_pow, scalingStableLaurent_unif, map_inv₀, mul_pow, mul_inv, _root_.inv_pow, _root_.inv_inv]
      simp only [map_sub, map_mul]
      rw [hio, scalingStable_io_phi d t ht, scalingStablePsi_fix, scalingStablePsi_C, map_inv₀, hK,
        MvPowerSeries.map_C, map_pow, scalingStable_algebraMap_C]
      simp only [map_mul, map_pow]
      ring
    have h5 := Ideal.mem_map_of_mem (scalingSetting p k (scalingCentre d v)).red key
    rw [← Setting.Fbar, hFbar] at h5
    convert h5 using 1
    rw [map_sub, map_mul, hred, ← RingHom.comp_apply, scalingStable_red_phi, RingHom.comp_apply,
      MvPowerSeries.map_C, map_pow, PowerSeries.constantCoeff_C, scalingStable_rho_eq,
      MvPowerSeries.smul_eq_C_mul]

end MonicSystem

end LargeCharacteristic

end
