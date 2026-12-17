import LargeCharacteristic.Stage.PhaseOneDefs

noncomputable section

universe u

open Polynomial IsLocalRing LaurentPolynomial

namespace LargeCharacteristic

section Components

variable {R : Type*} [CommRing R] {r : ℕ}

theorem phaseOneTwist_sum_component (x : Laurent R r) :
    ∑ l ∈ x.coeff.support, Laurent.component x l = x := by
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single x]
  rfl

theorem phaseOneTwist_coeff_sum_component (x : Laurent R r) (s : Finset (Fin r → ℤ))
    (m : Fin r → ℤ) :
    (∑ l ∈ s, Laurent.component x l).coeff m = if m ∈ s then x.coeff m else 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [Laurent.component, Laurent.monomial, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

theorem phaseOneTwist_eq_monomial {x : Laurent R r} {l : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree l) : x = Laurent.monomial l (x.coeff l) := by
  classical
  ext m
  simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · subst h
    rfl
  · exact hx m (Ne.symm h)

end Components

section Theta

variable {R : Type*} [CommRing R] {r : ℕ}

def phaseOneTwist_tUnit (A : Type*) [CommRing A] : (LaurentPolynomial A)ˣ where
  val := T 1
  inv := T (-1)
  val_inv := by rw [← T_add]; simp
  inv_val := by rw [← T_add]; simp

theorem phaseOneTwist_tUnit_zpow (A : Type*) [CommRing A] (n : ℤ) :
    ((phaseOneTwist_tUnit A ^ n : (LaurentPolynomial A)ˣ) : LaurentPolynomial A) = T n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih, T_add]
    rfl
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg, T_add]
    rfl

def phaseOneTwist_char (φ : (Fin r → ℤ) →+ ℤ) :
    Multiplicative (Fin r → ℤ) →* LaurentPolynomial (Laurent R r) where
  toFun l := LaurentPolynomial.C (Laurent.monomial (Multiplicative.toAdd l) 1) *
    T (φ (Multiplicative.toAdd l))
  map_one' := by
    simp only [toAdd_one, map_zero, T_zero, mul_one, Laurent.monomial]
    rw [← AddMonoidAlgebra.one_def, map_one]
  map_mul' a b := by
    simp only [toAdd_mul, map_add, T_add, Laurent.monomial]
    have h : (AddMonoidAlgebra.single (Multiplicative.toAdd a + Multiplicative.toAdd b) (1 : R)) =
        AddMonoidAlgebra.single (Multiplicative.toAdd a) 1 *
          AddMonoidAlgebra.single (Multiplicative.toAdd b) 1 := by
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
    rw [h, map_mul]
    ring

def phaseOneTwist_laurent (φ : (Fin r → ℤ) →+ ℤ) :
    Laurent R r →+* LaurentPolynomial (Laurent R r) :=
  (AddMonoidAlgebra.lift R (LaurentPolynomial (Laurent R r)) (Fin r → ℤ)
    (phaseOneTwist_char φ)).toRingHom

theorem phaseOneTwist_laurent_monomial (φ : (Fin r → ℤ) →+ ℤ) (l : Fin r → ℤ) (a : R) :
    phaseOneTwist_laurent φ (Laurent.monomial l a) =
      LaurentPolynomial.C (Laurent.monomial l a) * T (φ l) := by
  rw [phaseOneTwist_laurent, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Laurent.monomial,
    AddMonoidAlgebra.lift_single]
  simp only [phaseOneTwist_char, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Laurent.monomial]
  rw [Algebra.smul_def, ← mul_assoc, LaurentPolynomial.algebraMap_apply, ← map_mul]
  congr 2
  rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply,
    AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

theorem phaseOneTwist_laurent_apply (φ : (Fin r → ℤ) →+ ℤ) (x : Laurent R r) :
    phaseOneTwist_laurent φ x =
      ∑ l ∈ x.coeff.support, LaurentPolynomial.C (Laurent.component x l) * T (φ l) := by
  conv_lhs => rw [← phaseOneTwist_sum_component x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact phaseOneTwist_laurent_monomial φ l _

variable {S : Subalgebra R (Laurent R r)}

def phaseOneTwist_incl (S : Subalgebra R (Laurent R r)) :
    LaurentPolynomial S →+* LaurentPolynomial (Laurent R r) :=
  AddMonoidAlgebra.mapRingHom ℤ S.val.toRingHom

theorem phaseOneTwist_incl_coeff (G : LaurentPolynomial S) (n : ℤ) :
    (phaseOneTwist_incl S G).coeff n = (G.coeff n : Laurent R r) := by
  simp [phaseOneTwist_incl]

theorem phaseOneTwist_incl_injective : Function.Injective (phaseOneTwist_incl S) := by
  intro x y h
  refine LaurentPolynomial.ext fun n => ?_
  have := congrArg (fun z => z.coeff n) h
  simp only [phaseOneTwist_incl_coeff] at this
  exact Subtype.ext this

theorem phaseOneTwist_incl_C_mul_T (b : S) (n : ℤ) :
    phaseOneTwist_incl S (LaurentPolynomial.C b * T n) =
      LaurentPolynomial.C (b : Laurent R r) * T n := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T]
  ext m
  rw [phaseOneTwist_incl_coeff]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> rfl

variable (hS : IsGradedSubalgebra S)

def phaseOneTwist_thetaSum (φ : (Fin r → ℤ) →+ ℤ) (x : S) : LaurentPolynomial S :=
  ∑ l ∈ (x : Laurent R r).coeff.support,
    LaurentPolynomial.C (⟨Laurent.component (x : Laurent R r) l, hS x x.2 l⟩ : S) * T (φ l)

theorem phaseOneTwist_incl_thetaSum (φ : (Fin r → ℤ) →+ ℤ) (x : S) :
    phaseOneTwist_incl S (phaseOneTwist_thetaSum hS φ x) =
      phaseOneTwist_laurent φ (x : Laurent R r) := by
  rw [phaseOneTwist_laurent_apply, phaseOneTwist_thetaSum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [phaseOneTwist_incl_C_mul_T]

def phaseOneTwist_theta (φ : (Fin r → ℤ) →+ ℤ) : S →+* LaurentPolynomial S :=
  ((RingEquiv.ofBijective (phaseOneTwist_incl S).rangeRestrict
      ⟨fun _ _ h => phaseOneTwist_incl_injective (congrArg Subtype.val h),
        RingHom.rangeRestrict_surjective _⟩).symm.toRingHom).comp
    (((phaseOneTwist_laurent φ).comp S.val.toRingHom).codRestrict (phaseOneTwist_incl S).range
      (fun x => RingHom.mem_range.2 ⟨phaseOneTwist_thetaSum hS φ x, phaseOneTwist_incl_thetaSum hS φ x⟩))

theorem phaseOneTwist_incl_theta (φ : (Fin r → ℤ) →+ ℤ) (x : S) :
    phaseOneTwist_incl S (phaseOneTwist_theta hS φ x) =
      phaseOneTwist_laurent φ (x : Laurent R r) := by
  have h := (RingEquiv.ofBijective (phaseOneTwist_incl S).rangeRestrict
      ⟨fun _ _ h => phaseOneTwist_incl_injective (congrArg Subtype.val h),
        RingHom.rangeRestrict_surjective _⟩).apply_symm_apply
    ((((phaseOneTwist_laurent φ).comp S.val.toRingHom).codRestrict (phaseOneTwist_incl S).range
      (fun x => RingHom.mem_range.2 ⟨phaseOneTwist_thetaSum hS φ x, phaseOneTwist_incl_thetaSum hS φ x⟩)) x)
  exact congrArg Subtype.val h

theorem phaseOneTwist_theta_eq (φ : (Fin r → ℤ) →+ ℤ) (x : S) :
    phaseOneTwist_theta hS φ x = phaseOneTwist_thetaSum hS φ x :=
  phaseOneTwist_incl_injective (by rw [phaseOneTwist_incl_theta, phaseOneTwist_incl_thetaSum])

theorem phaseOneTwist_theta_homogeneous (φ : (Fin r → ℤ) →+ ℤ) {b : S} {m : Fin r → ℤ}
    (hb : (b : Laurent R r).IsHomogeneousOfDegree m) :
    phaseOneTwist_theta hS φ b = LaurentPolynomial.C b * T (φ m) := by
  apply phaseOneTwist_incl_injective
  rw [phaseOneTwist_incl_theta, phaseOneTwist_incl_C_mul_T, phaseOneTwist_eq_monomial hb,
    phaseOneTwist_laurent_monomial]

theorem phaseOneTwist_theta_coeff (φ : (Fin r → ℤ) →+ ℤ) (x : S) (c : ℤ) :
    (phaseOneTwist_theta hS φ x).coeff c =
      ∑ l ∈ (x : Laurent R r).coeff.support with φ l = c,
        (⟨Laurent.component (x : Laurent R r) l, hS x x.2 l⟩ : S) := by
  classical
  rw [phaseOneTwist_theta_eq, phaseOneTwist_thetaSum, AddMonoidAlgebra.coeff_sum,
    Finset.sum_apply', Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

end Theta

section Psi

variable {R : Type*} [CommRing R] {r : ℕ} {S : Subalgebra R (Laurent R r)}
  (hS : IsGradedSubalgebra S)

def phaseOneTwist_psi (φ : (Fin r → ℤ) →+ ℤ) : LaurentPolynomial S →+* LaurentPolynomial S :=
  LaurentPolynomial.eval₂ (phaseOneTwist_theta hS φ) (phaseOneTwist_tUnit S)

theorem phaseOneTwist_psi_C_mul_T (φ : (Fin r → ℤ) →+ ℤ) (b : S) (n : ℤ) :
    phaseOneTwist_psi hS φ (LaurentPolynomial.C b * T n) = phaseOneTwist_theta hS φ b * T n := by
  rw [phaseOneTwist_psi, eval₂_C_mul_T, phaseOneTwist_tUnit_zpow]

theorem phaseOneTwist_psi_C (φ : (Fin r → ℤ) →+ ℤ) (b : S) :
    phaseOneTwist_psi hS φ (LaurentPolynomial.C b) = phaseOneTwist_theta hS φ b := by
  rw [phaseOneTwist_psi, LaurentPolynomial.eval₂_C]

theorem phaseOneTwist_psi_T (φ : (Fin r → ℤ) →+ ℤ) (n : ℤ) :
    phaseOneTwist_psi hS φ (T n) = T n := by
  rw [phaseOneTwist_psi, eval₂_T, phaseOneTwist_tUnit_zpow]

theorem phaseOneTwist_sum_C_component (b : S) :
    ∑ l ∈ (b : Laurent R r).coeff.support,
      (⟨Laurent.component (b : Laurent R r) l, hS b b.2 l⟩ : S) = b := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  exact phaseOneTwist_sum_component _

theorem phaseOneTwist_psi_theta (φ : (Fin r → ℤ) →+ ℤ) (b : S) :
    phaseOneTwist_psi hS (-φ) (phaseOneTwist_theta hS φ b) = LaurentPolynomial.C b := by
  rw [phaseOneTwist_theta_eq, phaseOneTwist_thetaSum, map_sum]
  conv_rhs => rw [← phaseOneTwist_sum_C_component hS b, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [phaseOneTwist_psi_C_mul_T,
    phaseOneTwist_theta_homogeneous hS (-φ) (Laurent.monomial_isHomogeneousOfDegree l _),
    mul_assoc, ← T_add, AddMonoidHom.neg_apply, neg_add_cancel, T_zero, mul_one]

theorem phaseOneTwist_psi_psi (φ : (Fin r → ℤ) →+ ℤ) (G : LaurentPolynomial S) :
    phaseOneTwist_psi hS (-φ) (phaseOneTwist_psi hS φ G) = G := by
  induction G using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single n b =>
    rw [single_eq_C_mul_T, phaseOneTwist_psi_C_mul_T, map_mul, phaseOneTwist_psi_theta,
      phaseOneTwist_psi_T]

def phaseOneTwist_coeffIdeal (q : Ideal S) : Ideal (LaurentPolynomial S) :=
  RingHom.ker (AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk q))

theorem phaseOneTwist_mem_coeffIdeal (q : Ideal S) (G : LaurentPolynomial S) :
    G ∈ phaseOneTwist_coeffIdeal q ↔ ∀ n, G.coeff n ∈ q := by
  rw [phaseOneTwist_coeffIdeal, RingHom.mem_ker]
  constructor
  · intro h n
    have := congrArg (fun z => z.coeff n) h
    simp only [AddMonoidAlgebra.coeff_mapRingHom] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using this)
  · intro h
    refine LaurentPolynomial.ext fun n => ?_
    rw [AddMonoidAlgebra.coeff_mapRingHom, Ideal.Quotient.eq_zero_iff_mem.2 (h n)]
    rfl

theorem phaseOneTwist_theta_mem_coeffIdeal (φ : (Fin r → ℤ) →+ ℤ) (q : Ideal S)
    (hq : IsHomogeneousIdealOf q) {b : S} (hb : b ∈ q) :
    phaseOneTwist_theta hS φ b ∈ phaseOneTwist_coeffIdeal q := by
  rw [phaseOneTwist_mem_coeffIdeal]
  intro c
  rw [phaseOneTwist_theta_coeff]
  exact Ideal.sum_mem _ fun l _ => hq b hb l (hS b b.2 l)

theorem phaseOneTwist_psi_mem_coeffIdeal (φ : (Fin r → ℤ) →+ ℤ) (q : Ideal S)
    (hq : IsHomogeneousIdealOf q) {G : LaurentPolynomial S} (hG : G ∈ phaseOneTwist_coeffIdeal q) :
    phaseOneTwist_psi hS φ G ∈ phaseOneTwist_coeffIdeal q := by
  rw [← AddMonoidAlgebra.sum_coeff_single G, Finsupp.sum, map_sum]
  refine Ideal.sum_mem _ fun n _ => ?_
  rw [single_eq_C_mul_T, phaseOneTwist_psi_C_mul_T]
  exact Ideal.mul_mem_right _ _
    (phaseOneTwist_theta_mem_coeffIdeal hS φ q hq ((phaseOneTwist_mem_coeffIdeal q G).1 hG n))

theorem phaseOneTwist_psi_notMem_coeffIdeal (φ : (Fin r → ℤ) →+ ℤ) (q : Ideal S)
    (hq : IsHomogeneousIdealOf q) {G : LaurentPolynomial S} (hG : G ∉ phaseOneTwist_coeffIdeal q) :
    phaseOneTwist_psi hS φ G ∉ phaseOneTwist_coeffIdeal q := by
  intro h
  apply hG
  rw [← phaseOneTwist_psi_psi hS φ G]
  exact phaseOneTwist_psi_mem_coeffIdeal hS (-φ) q hq h

end Psi

section Local

variable {R : Type*} [CommRing R] {r : ℕ} {S : Subalgebra R (Laurent R r)}
  (hS : IsGradedSubalgebra S) (q : Ideal S) [q.IsPrime]

def phaseOneTwist_prime : Ideal (Localization.AtPrime q)[X] :=
  (maximalIdeal (Localization.AtPrime q)).map Polynomial.C

instance phaseOneTwist_prime_isPrime : (phaseOneTwist_prime q).IsPrime := by
  have := (maximalIdeal.isMaximal (Localization.AtPrime q)).isPrime
  exact Ideal.isPrime_map_C_of_isPrime

abbrev phaseOneTwist_ring := Localization.AtPrime (phaseOneTwist_prime q)

def phaseOneTwist_toRing : S →+* phaseOneTwist_ring q :=
  (algebraMap (Localization.AtPrime q)[X] (phaseOneTwist_ring q)).comp
    (Polynomial.C.comp (algebraMap S (Localization.AtPrime q)))

theorem phaseOneTwist_X_mem :
    (X : (Localization.AtPrime q)[X]) ∈ (phaseOneTwist_prime q).primeCompl := by
  intro h
  have h' : (X : (Localization.AtPrime q)[X]) ∈ phaseOneTwist_prime q := h
  rw [phaseOneTwist_prime, Ideal.mem_map_C_iff] at h'
  have := h' 1
  rw [coeff_X_one] at this
  exact (maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 this)

def phaseOneTwist_xUnit : (phaseOneTwist_ring q)ˣ :=
  (IsLocalization.map_units (phaseOneTwist_ring q) (⟨X, phaseOneTwist_X_mem q⟩ :
    (phaseOneTwist_prime q).primeCompl)).unit

theorem phaseOneTwist_xUnit_val :
    (phaseOneTwist_xUnit q : phaseOneTwist_ring q) = algebraMap _ _ (X : (Localization.AtPrime q)[X]) :=
  IsUnit.unit_spec _

def phaseOneTwist_ev : LaurentPolynomial S →+* phaseOneTwist_ring q :=
  LaurentPolynomial.eval₂ (phaseOneTwist_toRing q) (phaseOneTwist_xUnit q)

theorem phaseOneTwist_ev_toLaurent :
    (phaseOneTwist_ev q).comp Polynomial.toLaurent =
      (algebraMap _ (phaseOneTwist_ring q)).comp
        (Polynomial.mapRingHom (algebraMap S (Localization.AtPrime q))) := by
  refine Polynomial.ringHom_ext (fun b => ?_) ?_
  · simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.toLaurent_C, phaseOneTwist_ev,
      LaurentPolynomial.eval₂_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
    rfl
  · simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.toLaurent_X, phaseOneTwist_ev,
      LaurentPolynomial.eval₂_T, zpow_one, Polynomial.coe_mapRingHom, Polynomial.map_X,
      phaseOneTwist_xUnit_val]

theorem phaseOneTwist_mapL_toLaurent {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    (AddMonoidAlgebra.mapRingHom ℤ f).comp Polynomial.toLaurent =
      Polynomial.toLaurent.comp (Polynomial.mapRingHom f) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · refine LaurentPolynomial.ext fun n => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.toLaurent_C,
      Polynomial.coe_mapRingHom, Polynomial.map_C, AddMonoidAlgebra.coeff_mapRingHom,
      ← single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp
  · refine LaurentPolynomial.ext fun n => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.toLaurent_X,
      Polynomial.coe_mapRingHom, Polynomial.map_X, AddMonoidAlgebra.coeff_mapRingHom, T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp

theorem phaseOneTwist_mapL_T {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (n : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ f (T n) = T n := by
  refine LaurentPolynomial.ext fun m => ?_
  simp only [AddMonoidAlgebra.coeff_mapRingHom, T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  split_ifs <;> simp

theorem phaseOneTwist_toLaurent_mem_coeffIdeal (F : Polynomial S) :
    Polynomial.toLaurent F ∈ phaseOneTwist_coeffIdeal q ↔ ∀ n, F.coeff n ∈ q := by
  rw [phaseOneTwist_coeffIdeal, RingHom.mem_ker, ← RingHom.comp_apply,
    phaseOneTwist_mapL_toLaurent, RingHom.comp_apply, Polynomial.toLaurent_eq_zero,
    Polynomial.ext_iff]
  simp only [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero,
    Ideal.Quotient.eq_zero_iff_mem]

theorem phaseOneTwist_isUnit_ev {G : LaurentPolynomial S} (hG : G ∉ phaseOneTwist_coeffIdeal q) :
    IsUnit (phaseOneTwist_ev q G) := by
  obtain ⟨N, F, hF⟩ := LaurentPolynomial.exists_T_pow G
  have hFq : F.map (algebraMap S (Localization.AtPrime q)) ∈ (phaseOneTwist_prime q).primeCompl := by
    intro hmem'
    have hmem : F.map (algebraMap S (Localization.AtPrime q)) ∈ phaseOneTwist_prime q := hmem'
    apply hG
    rw [phaseOneTwist_prime, Ideal.mem_map_C_iff] at hmem
    have h0 : Polynomial.toLaurent F ∈ phaseOneTwist_coeffIdeal q := by
      rw [phaseOneTwist_toLaurent_mem_coeffIdeal]
      intro n
      have := hmem n
      rw [Polynomial.coeff_map] at this
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q _).1 this
    rw [hF, phaseOneTwist_coeffIdeal, RingHom.mem_ker, map_mul, phaseOneTwist_mapL_T] at h0
    rw [phaseOneTwist_coeffIdeal, RingHom.mem_ker]
    exact (isUnit_T _).mul_left_eq_zero.1 h0
  have hu := IsLocalization.map_units (phaseOneTwist_ring q)
    (⟨_, hFq⟩ : (phaseOneTwist_prime q).primeCompl)
  have h : algebraMap _ (phaseOneTwist_ring q) (F.map (algebraMap S (Localization.AtPrime q))) =
      phaseOneTwist_ev q G * phaseOneTwist_ev q (T N) := by
    rw [← map_mul, ← hF]
    exact (congrArg (fun f => f F) (phaseOneTwist_ev_toLaurent q)).symm
  rw [Subtype.coe_mk, h] at hu
  exact isUnit_of_mul_isUnit_left hu

def phaseOneTwist_psiS (φ : (Fin r → ℤ) →+ ℤ) : S →+* phaseOneTwist_ring q :=
  (phaseOneTwist_ev q).comp (phaseOneTwist_theta hS φ)

theorem phaseOneTwist_C_notMem_coeffIdeal {s : S} (hs : s ∉ q) :
    LaurentPolynomial.C s ∉ phaseOneTwist_coeffIdeal q := by
  rw [phaseOneTwist_mem_coeffIdeal]
  intro h
  apply hs
  have := h 0
  rwa [← single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this

theorem phaseOneTwist_isUnit_psiS (hq : IsHomogeneousIdealOf q) (φ : (Fin r → ℤ) →+ ℤ) (s : q.primeCompl) :
    IsUnit (phaseOneTwist_psiS hS q φ s) := by
  rw [phaseOneTwist_psiS, RingHom.comp_apply, ← phaseOneTwist_psi_C]
  exact phaseOneTwist_isUnit_ev q
    (phaseOneTwist_psi_notMem_coeffIdeal hS φ q hq (phaseOneTwist_C_notMem_coeffIdeal q s.2))

def phaseOneTwist_psiO (hq : IsHomogeneousIdealOf q) (φ : (Fin r → ℤ) →+ ℤ) : Localization.AtPrime q →+* phaseOneTwist_ring q :=
  IsLocalization.lift (M := q.primeCompl) (g := phaseOneTwist_psiS hS q φ)
    (phaseOneTwist_isUnit_psiS hS q hq φ)

def phaseOneTwist_psiPoly (hq : IsHomogeneousIdealOf q) (φ : (Fin r → ℤ) →+ ℤ) :
    (Localization.AtPrime q)[X] →+* phaseOneTwist_ring q :=
  Polynomial.eval₂RingHom (phaseOneTwist_psiO hS q hq φ) (phaseOneTwist_xUnit q : phaseOneTwist_ring q)

theorem phaseOneTwist_psiPoly_map (hq : IsHomogeneousIdealOf q) (φ : (Fin r → ℤ) →+ ℤ) :
    (phaseOneTwist_psiPoly hS q hq φ).comp (Polynomial.mapRingHom (algebraMap S (Localization.AtPrime q))) =
      (phaseOneTwist_ev q).comp ((phaseOneTwist_psi hS φ).comp Polynomial.toLaurent) := by
  refine Polynomial.ringHom_ext (fun b => ?_) ?_
  · simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
      phaseOneTwist_psiPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, phaseOneTwist_psiO,
      IsLocalization.lift_eq, Polynomial.toLaurent_C, phaseOneTwist_psi_C, phaseOneTwist_psiS]
  · simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
      phaseOneTwist_psiPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.toLaurent_X,
      phaseOneTwist_psi_T, phaseOneTwist_ev, LaurentPolynomial.eval₂_T, zpow_one]

theorem phaseOneTwist_isUnit_psiPoly (hq : IsHomogeneousIdealOf q) (φ : (Fin r → ℤ) →+ ℤ) (f : (phaseOneTwist_prime q).primeCompl) :
    IsUnit (phaseOneTwist_psiPoly hS q hq φ f) := by
  obtain ⟨b, hb, hbf⟩ := IsLocalization.integerNormalization_spec q.primeCompl
    (f : (Localization.AtPrime q)[X])
  set F := IsLocalization.integerNormalization q.primeCompl (f : (Localization.AtPrime q)[X])
  have hF : Polynomial.toLaurent F ∉ phaseOneTwist_coeffIdeal q := by
    intro hmem
    rw [phaseOneTwist_toLaurent_mem_coeffIdeal] at hmem
    apply f.2
    have hbfp : F.map (algebraMap S (Localization.AtPrime q)) ∈ phaseOneTwist_prime q := by
      rw [phaseOneTwist_prime, Ideal.mem_map_C_iff]
      intro n
      rw [Polynomial.coeff_map]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q _).2 (hmem n)
    rw [hbf, Algebra.smul_def, Polynomial.algebraMap_apply] at hbfp
    rcases Ideal.IsPrime.mem_or_mem inferInstance hbfp with h | h
    · exfalso
      rw [phaseOneTwist_prime, Ideal.mem_map_C_iff] at h
      have := h 0
      rw [Polynomial.coeff_C_zero] at this
      exact hb ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q _).1 this)
    · exact h
  have hunit := phaseOneTwist_isUnit_ev q (phaseOneTwist_psi_notMem_coeffIdeal hS φ q hq hF)
  have heq := congrArg (fun g => g F) (phaseOneTwist_psiPoly_map hS q hq φ)
  simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom] at heq
  rw [hbf, Algebra.smul_def, Polynomial.algebraMap_apply, map_mul] at heq
  rw [← heq] at hunit
  exact isUnit_of_mul_isUnit_right hunit

def phaseOneTwist_psiRing (hq : IsHomogeneousIdealOf q) (φ : (Fin r → ℤ) →+ ℤ) : phaseOneTwist_ring q →+* phaseOneTwist_ring q :=
  IsLocalization.lift (M := (phaseOneTwist_prime q).primeCompl) (g := phaseOneTwist_psiPoly hS q hq φ)
    (phaseOneTwist_isUnit_psiPoly hS q hq φ)

theorem phaseOneTwist_psiRing_algebraMap (hq : IsHomogeneousIdealOf q) (φ : (Fin r → ℤ) →+ ℤ) (f : (Localization.AtPrime q)[X]) :
    phaseOneTwist_psiRing hS q hq φ (algebraMap _ _ f) = phaseOneTwist_psiPoly hS q hq φ f :=
  IsLocalization.lift_eq _ _

theorem phaseOneTwist_psiRing_toRing (hq : IsHomogeneousIdealOf q) (φ : (Fin r → ℤ) →+ ℤ) (b : S) :
    phaseOneTwist_psiRing hS q hq φ (phaseOneTwist_toRing q b) =
      phaseOneTwist_ev q (phaseOneTwist_theta hS φ b) := by
  rw [phaseOneTwist_toRing, RingHom.comp_apply, phaseOneTwist_psiRing_algebraMap]
  simp only [RingHom.coe_comp, Function.comp_apply, phaseOneTwist_psiPoly,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, phaseOneTwist_psiO, IsLocalization.lift_eq,
    phaseOneTwist_psiS]

theorem phaseOneTwist_psiRing_xUnit (hq : IsHomogeneousIdealOf q) (φ : (Fin r → ℤ) →+ ℤ) :
    Units.map (phaseOneTwist_psiRing hS q hq φ : phaseOneTwist_ring q →* phaseOneTwist_ring q)
      (phaseOneTwist_xUnit q) = phaseOneTwist_xUnit q := by
  ext
  rw [Units.coe_map, MonoidHom.coe_coe, phaseOneTwist_xUnit_val, phaseOneTwist_psiRing_algebraMap]
  simp only [phaseOneTwist_psiPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  exact phaseOneTwist_xUnit_val q

theorem phaseOneTwist_psiRing_ev (hq : IsHomogeneousIdealOf q) (φ : (Fin r → ℤ) →+ ℤ) (G : LaurentPolynomial S) :
    phaseOneTwist_psiRing hS q hq φ (phaseOneTwist_ev q G) =
      phaseOneTwist_ev q (phaseOneTwist_psi hS φ G) := by
  induction G using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [RingHom.map_add, RingHom.map_add, hf, hg, RingHom.map_add, RingHom.map_add]
  | single n b =>
    rw [single_eq_C_mul_T, phaseOneTwist_psi_C_mul_T, RingHom.map_mul, RingHom.map_mul,
      RingHom.map_mul]
    simp only [phaseOneTwist_ev, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
    rw [← phaseOneTwist_ev, ← phaseOneTwist_psiRing_toRing hS q hq φ b]
    congr 1
    have := congrArg (fun u : (phaseOneTwist_ring q)ˣ => (u ^ n : (phaseOneTwist_ring q)ˣ).val)
      (phaseOneTwist_psiRing_xUnit hS q hq φ)
    simp only [← map_zpow, Units.coe_map, MonoidHom.coe_coe] at this
    exact this

theorem phaseOneTwist_psiRing_psiRing (hq : IsHomogeneousIdealOf q) (φ : (Fin r → ℤ) →+ ℤ) (y : phaseOneTwist_ring q) :
    phaseOneTwist_psiRing hS q hq (-φ) (phaseOneTwist_psiRing hS q hq φ y) = y := by
  have h : (phaseOneTwist_psiRing hS q hq (-φ)).comp (phaseOneTwist_psiRing hS q hq φ) =
      RingHom.id _ := by
    apply IsLocalization.ringHom_ext (phaseOneTwist_prime q).primeCompl
    refine Polynomial.ringHom_ext' ?_ ?_
    · apply IsLocalization.ringHom_ext q.primeCompl
      ext b
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
      change phaseOneTwist_psiRing hS q hq (-φ) (phaseOneTwist_psiRing hS q hq φ
        (phaseOneTwist_toRing q b)) = phaseOneTwist_toRing q b
      rw [phaseOneTwist_psiRing_toRing, phaseOneTwist_psiRing_ev, phaseOneTwist_psi_theta,
        phaseOneTwist_ev, LaurentPolynomial.eval₂_C]
    · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
      rw [← phaseOneTwist_xUnit_val]
      have h1 := congrArg Units.val (phaseOneTwist_psiRing_xUnit hS q hq φ)
      have h2 := congrArg Units.val (phaseOneTwist_psiRing_xUnit hS q hq (-φ))
      simp only [Units.coe_map, MonoidHom.coe_coe] at h1 h2
      rw [h1, h2]
  exact congrArg (fun g => g y) h

end Local

section Main

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] {r : ℕ}
  {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S) (q : Ideal S) [q.IsPrime]

theorem phaseOneTwist_algebraMap_eq (c : k) :
    algebraMap k (phaseOneTwist_ring q) c = phaseOneTwist_toRing q (algebraMap k S c) := by
  rw [phaseOneTwist_toRing, RingHom.comp_apply, RingHom.comp_apply,
    IsScalarTower.algebraMap_apply k (Localization.AtPrime q)[X] (phaseOneTwist_ring q),
    Polynomial.algebraMap_apply, IsScalarTower.algebraMap_apply k S (Localization.AtPrime q)]

theorem phaseOneTwist_theta_algebraMap (φ : (Fin r → ℤ) →+ ℤ) (c : k) :
    phaseOneTwist_theta hS φ (algebraMap k S c) = LaurentPolynomial.C (algebraMap k S c) := by
  have hb : ((algebraMap k S c : S) : Laurent R r).IsHomogeneousOfDegree 0 := by
    have : ((algebraMap k S c : S) : Laurent R r) = Laurent.monomial 0 (algebraMap k R c) := by
      rw [show ((algebraMap k S c : S) : Laurent R r) = algebraMap k (Laurent R r) c from rfl,
        AddMonoidAlgebra.coe_algebraMap]
      rfl
    rw [this]
    exact Laurent.monomial_isHomogeneousOfDegree _ _
  rw [phaseOneTwist_theta_homogeneous hS φ hb, map_zero, T_zero, mul_one]

def phaseOneTwist_algEquiv (hq : IsHomogeneousIdealOf q) (φ : (Fin r → ℤ) →+ ℤ) :
    phaseOneTwist_ring q ≃ₐ[k] phaseOneTwist_ring q :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom (phaseOneTwist_psiRing hS q hq φ)
      (phaseOneTwist_psiRing hS q hq (-φ))
      (RingHom.ext fun y => by
        have := phaseOneTwist_psiRing_psiRing hS q hq (-φ) y
        rwa [neg_neg] at this)
      (RingHom.ext fun y => phaseOneTwist_psiRing_psiRing hS q hq φ y))
    (fun c => by
      change phaseOneTwist_psiRing hS q hq φ _ = _
      rw [phaseOneTwist_algebraMap_eq, phaseOneTwist_psiRing_toRing, phaseOneTwist_theta_algebraMap,
        phaseOneTwist_ev, LaurentPolynomial.eval₂_C])

theorem phaseOneTwist_algEquiv_apply (hq : IsHomogeneousIdealOf q) (φ : (Fin r → ℤ) →+ ℤ)
    (y : phaseOneTwist_ring q) :
    phaseOneTwist_algEquiv (k := k) hS q hq φ y = phaseOneTwist_psiRing hS q hq φ y :=
  rfl

theorem phaseOneTwist_eftLocal {d : ℕ} (hE : EFTLocal k d (Localization.AtPrime q)) :
    EFTLocal k d (phaseOneTwist_ring q) where
  isLocalRing := inferInstance
  isDomain := by
    have := hE.isDomain
    infer_instance
  essFiniteType := by
    have := hE.essFiniteType
    have : Algebra.EssFiniteType k (Localization.AtPrime q)[X] :=
      Algebra.EssFiniteType.comp k (Localization.AtPrime q) _
    have : Algebra.EssFiniteType (Localization.AtPrime q)[X] (phaseOneTwist_ring q) :=
      Algebra.EssFiniteType.of_isLocalization _ (phaseOneTwist_prime q).primeCompl
    exact Algebra.EssFiniteType.comp k (Localization.AtPrime q)[X] _
  dim_le := by
    have := hE.essFiniteType
    have : IsNoetherianRing (Localization.AtPrime q) := Algebra.EssFiniteType.isNoetherianRing k _
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (phaseOneTwist_prime q) (phaseOneTwist_ring q),
      phaseOneTwist_prime, Polynomial.height_map_C, IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact hE.dim_le
  infinite_field := by
    obtain ⟨s, hs⟩ := hE.infinite_field
    have : IsScalarTower k (Localization.AtPrime q) (phaseOneTwist_ring q) :=
      IsScalarTower.of_algebraMap_eq fun c => rfl
    refine ⟨algebraMap (Localization.AtPrime q) (phaseOneTwist_ring q) s, fun g hg => ?_⟩
    rw [Polynomial.aeval_algebraMap_apply]
    exact (hs g hg).map _

end Main

section Descent

variable {R : Type*} [CommRing R] {r : ℕ} {S : Subalgebra R (Laurent R r)} (q : Ideal S) [q.IsPrime]

theorem phaseOneTwist_coeff_mem_of_toLaurent {B : Type*} [CommRing B] (J : Ideal B)
    (G : LaurentPolynomial B) (N : ℕ) (F : Polynomial B) (hF : Polynomial.toLaurent F = G * T N)
    (hJ : ∀ m, F.coeff m ∈ J) (n : ℤ) : G.coeff n ∈ J := by
  have h0 : Polynomial.toLaurent (F.map (Ideal.Quotient.mk J)) = 0 := by
    rw [Polynomial.toLaurent_eq_zero]
    ext m
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact hJ m
  have h1 := congrArg (fun g => g F) (phaseOneTwist_mapL_toLaurent (Ideal.Quotient.mk J))
  simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom] at h1
  rw [h0, hF, map_mul, phaseOneTwist_mapL_T] at h1
  have h2 := (isUnit_T _).mul_left_eq_zero.1 h1
  have h3 := congrArg (fun p => p.coeff n) h2
  simp only [AddMonoidAlgebra.coeff_mapRingHom] at h3
  exact Ideal.Quotient.eq_zero_iff_mem.1 h3

theorem phaseOneTwist_toLaurent_mem_coeffIdeal' (J : Ideal S) (F : Polynomial S) :
    Polynomial.toLaurent F ∈ phaseOneTwist_coeffIdeal J ↔ ∀ n, F.coeff n ∈ J := by
  rw [phaseOneTwist_coeffIdeal, RingHom.mem_ker, ← RingHom.comp_apply,
    phaseOneTwist_mapL_toLaurent, RingHom.comp_apply, Polynomial.toLaurent_eq_zero,
    Polynomial.ext_iff]
  simp only [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero,
    Ideal.Quotient.eq_zero_iff_mem]

theorem phaseOneTwist_algebraMap_ring_eq :
    algebraMap (Localization.AtPrime q) (phaseOneTwist_ring q) =
      (algebraMap (Localization.AtPrime q)[X] (phaseOneTwist_ring q)).comp Polynomial.C := by
  rw [IsScalarTower.algebraMap_eq (Localization.AtPrime q) (Localization.AtPrime q)[X]
    (phaseOneTwist_ring q), Polynomial.algebraMap_eq]

theorem phaseOneTwist_toRing_eq (x : S) :
    phaseOneTwist_toRing q x =
      algebraMap (Localization.AtPrime q) (phaseOneTwist_ring q) (algebraMap S _ x) := by
  rw [phaseOneTwist_algebraMap_ring_eq]
  rfl

set_option maxHeartbeats 2000000 in
theorem phaseOneTwist_descent (A : Ideal (Localization.AtPrime q)) (G : LaurentPolynomial S)
    (hG : phaseOneTwist_ev q G ∈
      A.map (algebraMap (Localization.AtPrime q) (phaseOneTwist_ring q))) (n : ℤ) :
    algebraMap S (Localization.AtPrime q) (G.coeff n) ∈ A := by
  obtain ⟨N, F, hF⟩ := LaurentPolynomial.exists_T_pow G
  have h1 : algebraMap _ (phaseOneTwist_ring q) (F.map (algebraMap S (Localization.AtPrime q))) ∈
      (A.map Polynomial.C).map (algebraMap _ (phaseOneTwist_ring q)) := by
    have e1 : algebraMap _ (phaseOneTwist_ring q) (F.map (algebraMap S (Localization.AtPrime q))) =
        phaseOneTwist_ev q G * phaseOneTwist_ev q (T N) := by
      rw [← RingHom.map_mul, ← hF]
      exact (congrArg (fun f => f F) (phaseOneTwist_ev_toLaurent q)).symm
    have e2 : (A.map Polynomial.C).map (algebraMap _ (phaseOneTwist_ring q)) =
        A.map (algebraMap (Localization.AtPrime q) (phaseOneTwist_ring q)) := by
      rw [Ideal.map_map, phaseOneTwist_algebraMap_ring_eq]
    rw [e1, e2]
    exact Ideal.mul_mem_right _ _ hG
  obtain ⟨⟨y, s⟩, hys⟩ := (IsLocalization.mem_map_algebraMap_iff
    (phaseOneTwist_prime q).primeCompl (phaseOneTwist_ring q)).1 h1
  rw [← RingHom.map_mul] at hys
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (phaseOneTwist_prime q).primeCompl
    (phaseOneTwist_ring q)).1 hys
  have hh : (c : (Localization.AtPrime q)[X]) * s ∉ phaseOneTwist_prime q :=
    (phaseOneTwist_prime q).primeCompl.mul_mem c.2 s.2
  have hhF : (c : (Localization.AtPrime q)[X]) * s * F.map (algebraMap S (Localization.AtPrime q)) ∈
      A.map Polynomial.C := by
    have : (c : (Localization.AtPrime q)[X]) * s * F.map (algebraMap S (Localization.AtPrime q)) =
        (c : (Localization.AtPrime q)[X]) * (y : (Localization.AtPrime q)[X]) := by
      rw [← hc, mul_assoc, mul_comm (s : (Localization.AtPrime q)[X])]
    rw [this]
    exact Ideal.mul_mem_left _ _ y.2
  have hmap : ((c : (Localization.AtPrime q)[X]) * s * F.map (algebraMap S (Localization.AtPrime q))).map
      (Ideal.Quotient.mk A) = 0 := by
    ext m
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.mem_map_C_iff.1 hhF) m
  rw [Polynomial.map_mul] at hmap
  have hnzd : ∀ a : Localization.AtPrime q ⧸ A,
      a • ((c : (Localization.AtPrime q)[X]) * s).map (Ideal.Quotient.mk A) = 0 → a = 0 := by
    intro a ha
    have hh' : ¬ ∀ m, ((c : (Localization.AtPrime q)[X]) * s).coeff m ∈
        maximalIdeal (Localization.AtPrime q) :=
      fun H => hh (Ideal.mem_map_C_iff.2 H)
    push Not at hh'
    obtain ⟨m, hm⟩ := hh'
    have hu : IsUnit (Ideal.Quotient.mk A (((c : (Localization.AtPrime q)[X]) * s).coeff m)) :=
      (IsLocalRing.notMem_maximalIdeal.1 hm).map _
    have := congrArg (fun p => p.coeff m) ha
    simp only [Polynomial.coeff_smul, Polynomial.coeff_map, smul_eq_mul,
      Polynomial.coeff_zero] at this
    exact hu.mul_left_eq_zero.1 this
  have hF0 : (F.map (algebraMap S (Localization.AtPrime q))).map (Ideal.Quotient.mk A) = 0 :=
    Polynomial.eq_zero_of_mul_eq_zero_of_smul _ hnzd _ hmap
  have hJ : ∀ m, F.coeff m ∈ A.comap (algebraMap S (Localization.AtPrime q)) := by
    intro m
    have := Polynomial.ext_iff.1 hF0 m
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_zero,
      Ideal.Quotient.eq_zero_iff_mem] at this
    rw [Ideal.mem_comap]
    exact this
  exact Ideal.mem_comap.1 (phaseOneTwist_coeff_mem_of_toLaurent _ G N F hF hJ n)

end Descent

section Slices

variable {R : Type*} [CommRing R] {r : ℕ} {S : Subalgebra R (Laurent R r)}
  (hS : IsGradedSubalgebra S)

theorem phaseOneTwist_isHomogeneous_of_forall_coeff (J : Ideal S)
    (hJ : ∀ x ∈ J, ∀ (j : Fin r) (c : ℤ),
      (phaseOneTwist_theta hS (Pi.evalAddMonoidHom (fun _ => ℤ) j) x).coeff c ∈ J) :
    IsHomogeneousIdealOf J := by
  classical
  have key : ∀ n : ℕ, ∀ x ∈ J, (x : Laurent R r).coeff.support.card ≤ n → ∀ l,
      (⟨Laurent.component (x : Laurent R r) l, hS x x.2 l⟩ : S) ∈ J := by
    intro n
    induction n with
    | zero =>
      intro x _ hcard l
      have hempty := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
      have hl : (x : Laurent R r).coeff l = 0 :=
        Finsupp.notMem_support_iff.1 (by rw [hempty]; exact Finset.notMem_empty l)
      have : (⟨Laurent.component (x : Laurent R r) l, hS x x.2 l⟩ : S) = 0 := by
        apply Subtype.ext
        simp [Laurent.component, Laurent.monomial, hl]
      rw [this]
      exact J.zero_mem
    | succ n ih =>
      intro x hx hcard l
      by_cases hl : l ∈ (x : Laurent R r).coeff.support
      · by_cases hex : ∃ l' ∈ (x : Laurent R r).coeff.support, l' ≠ l
        · obtain ⟨l', hl', hne⟩ := hex
          obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
          set y := (phaseOneTwist_theta hS (Pi.evalAddMonoidHom (fun _ => ℤ) j) x).coeff (l j)
            with hy_def
          have hy : y ∈ J := hJ x hx j (l j)
          have hyval : (y : Laurent R r) = ∑ m ∈ (x : Laurent R r).coeff.support with m j = l j,
              Laurent.component (x : Laurent R r) m := by
            rw [hy_def, phaseOneTwist_theta_coeff, AddSubmonoidClass.coe_finsetSum]
            rfl
          have hycoeff : ∀ m, (y : Laurent R r).coeff m =
              if m ∈ (x : Laurent R r).coeff.support.filter (fun m => m j = l j) then
                (x : Laurent R r).coeff m else 0 := by
            intro m
            rw [hyval, phaseOneTwist_coeff_sum_component]
          have hsupp : (y : Laurent R r).coeff.support ⊆
              (x : Laurent R r).coeff.support.filter (fun m => m j = l j) := by
            intro m hm
            rw [Finsupp.mem_support_iff, hycoeff] at hm
            by_contra h
            exact hm (if_neg h)
          have hlt : ((x : Laurent R r).coeff.support.filter (fun m => m j = l j)).card <
              (x : Laurent R r).coeff.support.card :=
            Finset.card_lt_card (Finset.filter_ssubset.2 ⟨l', hl', hj⟩)
          have hcy : (y : Laurent R r).coeff.support.card ≤ n := by
            have := Finset.card_le_card hsupp
            omega
          have hcomp : Laurent.component (y : Laurent R r) l = Laurent.component (x : Laurent R r) l := by
            simp only [Laurent.component]
            rw [hycoeff, if_pos]
            exact Finset.mem_filter.2 ⟨hl, rfl⟩
          have := ih y hy hcy l
          have e : (⟨Laurent.component (x : Laurent R r) l, hS x x.2 l⟩ : S) =
              ⟨Laurent.component (y : Laurent R r) l, hS y y.2 l⟩ := Subtype.ext hcomp.symm
          rw [e]
          exact this
        · push Not at hex
          have hxl : (⟨Laurent.component (x : Laurent R r) l, hS x x.2 l⟩ : S) = x := by
            apply Subtype.ext
            change Laurent.component (x : Laurent R r) l = (x : Laurent R r)
            conv_rhs => rw [← phaseOneTwist_sum_component (x : Laurent R r)]
            rw [Finset.sum_eq_single l (fun b hb hne => absurd (hex b hb) hne)
              (fun h => absurd hl h)]
          rw [hxl]
          exact hx
      · have hl0 : (x : Laurent R r).coeff l = 0 := Finsupp.notMem_support_iff.1 hl
        have : (⟨Laurent.component (x : Laurent R r) l, hS x x.2 l⟩ : S) = 0 := by
          apply Subtype.ext
          simp [Laurent.component, Laurent.monomial, hl0]
        rw [this]
        exact J.zero_mem
  intro x hx l _
  exact key _ x hx le_rfl l

end Slices

section Final

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] {r : ℕ}

set_option maxHeartbeats 3000000 in

theorem phaseOneTwist_isHomogeneous_comap_ideal_of_graded {d : ℕ} (I : StageInvariant k d)
    {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S) (q : Ideal S) [q.IsPrime]
    (hq : IsHomogeneousIdealOf q) (hE : EFTLocal k d (Localization.AtPrime q)) {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1) :
    IsHomogeneousIdealOf
      ((I.ideal (Localization.AtPrime q) a).comap (algebraMap S (Localization.AtPrime q))) := by
  apply phaseOneTwist_isHomogeneous_of_forall_coeff hS
  intro x hx j c
  have hE' := phaseOneTwist_eftLocal q hE
  have hsep := (I.sep (Localization.AtPrime q) hE (phaseOneTwist_prime q) rfl).2 a ha ha'
  have hmap := (I.map_algEquiv (phaseOneTwist_ring q) (phaseOneTwist_ring q)
    (phaseOneTwist_algEquiv (k := k) hS q hq (Pi.evalAddMonoidHom (fun _ => ℤ) j)) hE').2.2.1 a ha ha'
  have hsep' : I.ideal (phaseOneTwist_ring q) a = (I.ideal (Localization.AtPrime q) a).map
      (algebraMap (Localization.AtPrime q) (phaseOneTwist_ring q)) := hsep
  rw [Ideal.mem_comap]
  apply phaseOneTwist_descent q (I.ideal (Localization.AtPrime q) a)
  rw [← hsep']
  have h1 : algebraMap (Localization.AtPrime q) (phaseOneTwist_ring q)
      (algebraMap S (Localization.AtPrime q) x) ∈ I.ideal (phaseOneTwist_ring q) a := by
    rw [hsep']
    exact Ideal.mem_map_of_mem _ hx
  have h2 := Ideal.mem_map_of_mem
    (phaseOneTwist_algEquiv (k := k) hS q hq (Pi.evalAddMonoidHom (fun _ => ℤ) j)) h1
  rw [← hmap, phaseOneTwist_algEquiv_apply, ← phaseOneTwist_toRing_eq,
    phaseOneTwist_psiRing_toRing] at h2
  exact h2

variable {d : ℕ} (I : StageInvariant k d) (st : AffineStage R r)

theorem phaseOneTwist_isHomogeneous_comap_ideal (q : Ideal st.algebra) [q.IsPrime]
    (hq : IsHomogeneousIdealOf q) (hE : EFTLocal k d (Localization.AtPrime q)) {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1) :
    IsHomogeneousIdealOf ((I.ideal (Localization.AtPrime q) a).comap
      (algebraMap st.algebra (Localization.AtPrime q))) :=
  phaseOneTwist_isHomogeneous_comap_ideal_of_graded I st.algebra_isGraded q hq hE ha ha'

end Final

end LargeCharacteristic
