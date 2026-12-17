import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Polynomial

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def bireesCoeffModule (I J : Ideal A) (ν : ℕ × ℕ) : Submodule A K :=
  Submodule.map (Algebra.linearMap A K) (I ^ ν.1 * J ^ ν.2)

lemma mem_bireesCoeffModule {I J : Ideal A} {ν : ℕ × ℕ} {x : K} :
    x ∈ bireesCoeffModule I J ν ↔ ∃ a ∈ I ^ ν.1 * J ^ ν.2, algebraMap A K a = x := by
  simp [bireesCoeffModule]

lemma ideal_bipow_pow (I J : Ideal A) (k : ℕ) (ν : ℕ × ℕ) :
    (I ^ ν.1 * J ^ ν.2) ^ k = I ^ (k • ν).1 * J ^ (k • ν).2 := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← pow_mul, mul_comm]

lemma ideal_bipow_mul (I J : Ideal A) (α β : ℕ × ℕ) :
    (I ^ α.1 * J ^ α.2) * (I ^ β.1 * J ^ β.2) = I ^ (α + β).1 * J ^ (α + β).2 := by
  simp only [Prod.fst_add, Prod.snd_add, pow_add]; ring

lemma bireesCoeffModule_mul_mem {I J : Ideal A} {α β : ℕ × ℕ} {x y : K} (hx : x ∈ bireesCoeffModule I J α)
    (hy : y ∈ bireesCoeffModule I J β) : x * y ∈ bireesCoeffModule I J (α + β) := by
  rw [mem_bireesCoeffModule] at *
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a * b, ideal_bipow_mul I J α β ▸ Ideal.mul_mem_mul ha hb, map_mul _ _ _⟩

variable (K) in
def bireesAlgebra (I J : Ideal A) : Subalgebra A (AddMonoidAlgebra K (ℕ × ℕ)) where
  carrier := {F | ∀ ν, F.coeff ν ∈ bireesCoeffModule I J ν}
  mul_mem' {F H} hF hH ν := by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    refine Submodule.sum_mem _ fun m₁ _ => Submodule.sum_mem _ fun m₂ _ => ?_
    dsimp only
    split_ifs with h
    · rw [← h]; exact bireesCoeffModule_mul_mem (hF _) (hH _)
    · exact Submodule.zero_mem _
  add_mem' {F H} hF hH ν := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact Submodule.add_mem _ (hF ν) (hH ν)
  algebraMap_mem' c ν := by
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs with h
    · subst h; rw [mem_bireesCoeffModule]; exact ⟨c, by simp, rfl⟩
    · exact Submodule.zero_mem _

open AddMonoidAlgebra in
lemma isIntegral_single_of_integralOverIdeal {I J : Ideal A} {ν : ℕ × ℕ} {x : K}
    (h : IsIntegralOverIdeal (I ^ ν.1 * J ^ ν.2) x) : IsIntegral (bireesAlgebra K I J) (single ν x) := by
  obtain ⟨n, a, ha, he⟩ := h
  have hb : ∀ i, single ((i + 1) • ν) (algebraMap A K (a (i + 1))) ∈ bireesAlgebra K I J := by
    intro i μ
    rw [coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; rw [mem_bireesCoeffModule]; exact ⟨a (i + 1), ideal_bipow_pow I J (i + 1) ν ▸ ha (i + 1), rfl⟩
    · exact Submodule.zero_mem _
  refine ⟨X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), C (⟨_, hb i⟩ : bireesAlgebra K I J) * X ^ (n - i), ?_, ?_⟩
  · apply monic_X_pow_add
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast (by omega : n - i < n + 1))
  · have hterm : ∀ i ∈ Finset.range (n + 1),
        eval₂ (algebraMap (bireesAlgebra K I J) (AddMonoidAlgebra K (ℕ × ℕ))) (single ν x)
          (C (⟨_, hb i⟩ : bireesAlgebra K I J) * X ^ (n - i)) =
        single ((n + 1) • ν) (algebraMap A K (a (i + 1)) * x ^ (n - i)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [eval₂_mul, eval₂_C, eval₂_X_pow, single_pow]
      change single _ _ * single _ _ = _
      rw [single_mul_single, ← add_smul, show i + 1 + (n - i) = n + 1 by omega]
    rw [eval₂_add, eval₂_finsetSum, Finset.sum_congr rfl hterm, eval₂_X_pow, single_pow]
    have hs : ∀ (m : ℕ × ℕ) (g : ℕ → K) (s : Finset ℕ), ∑ i ∈ s, single m (g i) = single m (∑ i ∈ s, g i) :=
      fun m g s => (map_sum (singleAddHom m) g s).symm
    rw [hs, ← single_add, he, single_zero]

open AddMonoidAlgebra in
lemma integralOverIdeal_of_isIntegral_single {I J : Ideal A} {ν : ℕ × ℕ} {x : K}
    (h : IsIntegral (bireesAlgebra K I J) (single ν x)) : IsIntegralOverIdeal (I ^ ν.1 * J ^ ν.2) x := by
  classical
  obtain ⟨p, hp, he⟩ := h
  obtain ⟨n, hn⟩ : ∃ n, p.natDegree = n := ⟨_, rfl⟩
  choose f hf1 hf2 using fun k μ => mem_bireesCoeffModule.mp ((p.coeff k).2 μ)
  have E : x ^ n + ∑ k ∈ Finset.range n, algebraMap A K (f k ((n - k) • ν)) * x ^ k = 0 := by
    rw [hp.as_sum, hn] at he
    have := congrArg (fun F : AddMonoidAlgebra K (ℕ × ℕ) => F.coeff (n • ν)) he
    simp only [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow, single_pow] at this
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at this
    rw [← this]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [hf2, coeff_mul_single_eq_coeff_mul ((n - k) • ν)]
    · rfl
    · intro m _
      have e : (n - k) • ν + k • ν = n • ν := by rw [← add_smul, Nat.sub_add_cancel hk.le]
      exact ⟨fun h => add_right_cancel (h.trans e.symm), fun h => h ▸ e⟩
  refine ⟨n, fun j => if j ≤ n then f (n - j) (j • ν) else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs
    · rw [ideal_bipow_pow]; exact hf1 _ _
    · exact Submodule.zero_mem _
  · have E' := congrArg (x * ·) E
    simp only [mul_add, Finset.mul_sum, mul_zero] at E'
    dsimp only
    rw [Finset.sum_range_succ, if_neg (by omega), map_zero, zero_mul, add_zero]
    rw [← Finset.sum_range_reflect] at E'
    rw [← E', pow_succ']
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [if_pos (by omega), show n - (i + 1) = n - 1 - i by omega, show n - (n - 1 - i) = i + 1 by omega,
      show n - i = n - 1 - i + 1 by omega, pow_succ']
    ring

lemma integralOverIdeal_bipow_iff_isIntegral_single {I J : Ideal A} {ν : ℕ × ℕ} {x : K} :
    IsIntegralOverIdeal (I ^ ν.1 * J ^ ν.2) x ↔ IsIntegral (bireesAlgebra K I J) (AddMonoidAlgebra.single ν x) :=
  ⟨isIntegral_single_of_integralOverIdeal, integralOverIdeal_of_isIntegral_single⟩

lemma ideal_pow_mul_product_pow (𝔠 IS : Ideal A) (ν : ℕ × ℕ) :
    𝔠 ^ ν.1 * (𝔠 * IS) ^ ν.2 = 𝔠 ^ (ν.1 + ν.2) * IS ^ ν.2 := by
  rw [mul_pow, pow_add]; ring

lemma integralOverIdeal_mono {I I' : Ideal A} (h : I ≤ I') {x : K} (hx : IsIntegralOverIdeal I x) : IsIntegralOverIdeal I' x := by
  obtain ⟨n, a, ha, he⟩ := hx
  exact ⟨n, a, fun i => Ideal.pow_right_mono h i (ha i), he⟩

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

open AddMonoidAlgebra in
noncomputable def normalBireesData (𝔠 IS : Ideal A) : BigradedData A K where
  piece ν :=
    { carrier := {x | IsIntegral (bireesAlgebra K 𝔠 (𝔠 * IS)) (single ν x)}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, single_add] at *; exact hx.add hy
      zero_mem' := by simp only [Set.mem_ofPred_eq, single_zero]; exact isIntegral_zero
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq] at *
        rw [← smul_single, Algebra.smul_def, IsScalarTower.algebraMap_apply A (bireesAlgebra K 𝔠 (𝔠 * IS))]
        exact isIntegral_algebraMap.mul hx }
  one_mem_piece := by
    change IsIntegral _ (single 0 (1 : K))
    rw [← one_def]; exact isIntegral_one
  mul_mem_piece ν ν' x y hx hy := by
    change IsIntegral _ (single (ν + ν') (x * y))
    rw [← single_mul_single]; exact IsIntegral.mul hx hy
  piece_step n n' x hx := by
    change IsIntegral (bireesAlgebra K 𝔠 (𝔠 * IS)) (single (n, n' + 1) x) at hx
    change IsIntegral (bireesAlgebra K 𝔠 (𝔠 * IS)) (single (n + 1, n') x)
    rw [← integralOverIdeal_bipow_iff_isIntegral_single, ideal_pow_mul_product_pow] at *
    refine integralOverIdeal_mono ?_ hx
    dsimp only
    rw [show n + (n' + 1) = n + 1 + n' by omega, pow_succ, ← mul_assoc]
    exact Ideal.mul_le_left (I := 𝔠 ^ (n + 1 + n') * IS ^ n') (J := IS)
  baseIdeal := IS

lemma normalBireesData_isRees (𝔠 IS : Ideal A) : IsReesData (normalBireesData (K := K) 𝔠 IS) 𝔠 IS := by
  refine ⟨rfl, fun ν => ?_⟩
  ext x
  change IsIntegral _ _ ↔ _
  rw [← integralOverIdeal_bipow_iff_isIntegral_single, ideal_pow_mul_product_pow]
  rfl

theorem normalBirees_exists : ReesDataExists.{u} :=
  fun _ _ _ _ _ 𝔠 IS => ⟨normalBireesData 𝔠 IS, normalBireesData_isRees 𝔠 IS⟩

end

section

attribute [local instance] Polynomial.algebra

lemma isIntegral_map_of_forall_mem_range {R S T U : Type*} [CommRing R] [CommRing S] [CommRing T]
    [CommRing U] [Algebra R S] [Algebra T U] (ψ : S →+* U) (hinj : Function.Injective (algebraMap T U))
    (hmem : ∀ r : R, ψ (algebraMap R S r) ∈ (algebraMap T U).range) {x : S} (hx : IsIntegral R x) :
    IsIntegral T (ψ x) := by
  let e := RingEquiv.ofBijective (algebraMap T U).rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  let φ : R →+* T := e.symm.toRingHom.comp ((ψ.comp (algebraMap R S)).codRestrict _ hmem)
  refine hx.map_of_comp_eq φ ψ ?_
  ext r
  have := e.apply_symm_apply ⟨ψ (algebraMap R S r), hmem r⟩
  exact congrArg Subtype.val this

lemma isIntegral_trans_subalgebra {A G : Type*} [CommRing A] [CommRing G] [Algebra A G]
    {S R : Subalgebra A G} (h : ∀ s ∈ S, IsIntegral R s) {y : G} (hy : IsIntegral S y) :
    IsIntegral R y := by
  let ι : S →+* integralClosure R G :=
    { toFun := fun s => ⟨s, h s s.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hyC : IsIntegral (integralClosure R G) y := by
    obtain ⟨p, hp, he⟩ := hy
    refine ⟨p.map ι, hp.map ι, ?_⟩
    rw [eval₂_map]; exact he
  let C := integralClosure R G
  letI aRC : Algebra R C := C.algebra
  letI aCG : Algebra C G := C.toAlgebra
  letI aRG : Algebra R G := R.toAlgebra
  letI : @IsScalarTower R C G aRC.toSMul aCG.toSMul aRG.toSMul :=
    @IsScalarTower.of_algebraMap_eq R C G R.toCommSemiring C.toCommSemiring inferInstance
      aRC aCG aRG (fun _ => rfl)
  exact isIntegral_trans (A := C) y hyC

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

variable (K) in
noncomputable def bigradingHom : AddMonoidAlgebra K (ℕ × ℕ) →ₐ[K] (AddMonoidAlgebra K (ℕ × ℕ))[X][X] :=
  AddMonoidAlgebra.lift K _ (ℕ × ℕ)
    { toFun := fun m : Multiplicative (ℕ × ℕ) => C (C (AddMonoidAlgebra.single (Multiplicative.toAdd m) 1) *
          X ^ (Multiplicative.toAdd m).1) * X ^ (Multiplicative.toAdd m).2
      map_one' := by simp [← AddMonoidAlgebra.one_def]
      map_mul' := fun a b => by
        have hs : AddMonoidAlgebra.single (Multiplicative.toAdd a + Multiplicative.toAdd b) (1 : K) =
            AddMonoidAlgebra.single (Multiplicative.toAdd a) 1 *
              AddMonoidAlgebra.single (Multiplicative.toAdd b) 1 := by
          rw [AddMonoidAlgebra.single_mul_single, mul_one]
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, pow_add, hs, map_mul]
        ring }

lemma bigradingHom_single (ν : ℕ × ℕ) (x : K) :
    bigradingHom K (AddMonoidAlgebra.single ν x) = C (C (AddMonoidAlgebra.single ν x) * X ^ ν.1) * X ^ ν.2 := by
  rw [bigradingHom, AddMonoidAlgebra.lift_single]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [← smul_mul_assoc, smul_C, ← smul_mul_assoc, smul_C, AddMonoidAlgebra.smul_single, smul_eq_mul,
    mul_one]

lemma bigradingHom_coeff (F : AddMonoidAlgebra K (ℕ × ℕ)) (a b : ℕ) :
    ((bigradingHom K F).coeff b).coeff a = AddMonoidAlgebra.single (a, b) (F.coeff (a, b)) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F H hF hH => simp [map_add, hF, hH, AddMonoidAlgebra.single_add]
  | single ν x =>
    obtain ⟨ν₁, ν₂⟩ := ν
    rw [bigradingHom_single, coeff_C_mul_X_pow]
    by_cases hb : b = ν₂
    · by_cases ha : a = ν₁
      · subst ha hb; simp
      · simp [hb, ha, AddMonoidAlgebra.coeff_single]
    · simp [hb, AddMonoidAlgebra.coeff_single]

lemma algebraMap_polynomial_polynomial_injective (Q : BigradedData A K) :
    Function.Injective (algebraMap (Q.bigradedAlgebra[X][X]) ((AddMonoidAlgebra K (ℕ × ℕ))[X][X])) := by
  rw [Polynomial.algebraMap_def, coe_mapRingHom]
  refine Polynomial.map_injective _ ?_
  rw [Polynomial.algebraMap_def, coe_mapRingHom]
  exact Polynomial.map_injective _ Subtype.val_injective

lemma bigradingHom_mem_range (Q : BigradedData A K) {s : AddMonoidAlgebra K (ℕ × ℕ)} (hs : s ∈ Q.bigradedAlgebra) :
    bigradingHom K s ∈ (algebraMap (Q.bigradedAlgebra[X][X]) ((AddMonoidAlgebra K (ℕ × ℕ))[X][X])).range := by
  have hgen : ∀ ν x, x ∈ Q.piece ν → bigradingHom K (AddMonoidAlgebra.single ν x) ∈
      (algebraMap (Q.bigradedAlgebra[X][X]) ((AddMonoidAlgebra K (ℕ × ℕ))[X][X])).range := by
    intro ν x hx
    refine ⟨C (C ⟨_, Q.bigradedMonomial_mem hx⟩ * X ^ ν.1) * X ^ ν.2, ?_⟩
    rw [bigradingHom_single]
    simp [Polynomial.algebraMap_def, bigradedMonomial]
  induction hs using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨ν, x, hx, rfl⟩ := hf
    exact hgen ν x hx
  | algebraMap r =>
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_eq_smul_one]
    exact hgen 0 _ (Submodule.smul_mem _ r Q.one_mem_piece)
  | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
  | mul f g _ _ hf hg => rw [map_mul]; exact mul_mem hf hg

lemma isIntegral_single_coeff_of_isIntegral (Q : BigradedData A K) {F : AddMonoidAlgebra K (ℕ × ℕ)} (hF : IsIntegral Q.bigradedAlgebra F)
    (ν : ℕ × ℕ) : IsIntegral Q.bigradedAlgebra (AddMonoidAlgebra.single ν (F.coeff ν)) := by
  have h1 : IsIntegral (Q.bigradedAlgebra[X][X]) (bigradingHom K F) :=
    isIntegral_map_of_forall_mem_range ((bigradingHom K).toRingHom) (algebraMap_polynomial_polynomial_injective Q)
      (fun r => bigradingHom_mem_range Q r.2) hF
  have h2 := (h1.coeff ν.2).coeff ν.1
  rwa [bigradingHom_coeff] at h2

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma isIntegral_over_bireesAlgebra {Q : BigradedData A K} {𝔠 IS : Ideal A} (hQ : IsReesData Q 𝔠 IS)
    {s : AddMonoidAlgebra K (ℕ × ℕ)} (hs : s ∈ Q.bigradedAlgebra) : IsIntegral (bireesAlgebra K 𝔠 (𝔠 * IS)) s := by
  induction hs using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨ν, x, hx, rfl⟩ := hf
    have h' : x ∈ (Q.piece ν : Set K) := hx
    rw [hQ.2 ν] at h'
    rw [bigradedMonomial, ← integralOverIdeal_bipow_iff_isIntegral_single, ideal_pow_mul_product_pow]; exact h'
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply A (bireesAlgebra K 𝔠 (𝔠 * IS))]; exact isIntegral_algebraMap
  | add f g _ _ hf hg => exact hf.add hg
  | mul f g _ _ hf hg => exact hf.mul hg

lemma mem_gradedPiece_of_isIntegral_single {Q : BigradedData A K} {𝔠 IS : Ideal A} (hQ : IsReesData Q 𝔠 IS) {ν : ℕ × ℕ} {x : K}
    (h : IsIntegral Q.bigradedAlgebra (AddMonoidAlgebra.single ν x)) : x ∈ Q.piece ν := by
  have h' := isIntegral_trans_subalgebra (fun s hs => isIntegral_over_bireesAlgebra hQ hs) h
  rw [← integralOverIdeal_bipow_iff_isIntegral_single, ideal_pow_mul_product_pow] at h'
  have h'' : x ∈ (Q.piece ν : Set K) := by rw [hQ.2 ν]; exact h'
  exact h''

theorem mem_subalgebra_of_isIntegral {Q : BigradedData A K} {𝔠 IS : Ideal A} (hQ : IsReesData Q 𝔠 IS)
    {F : AddMonoidAlgebra K (ℕ × ℕ)} (hF : IsIntegral Q.bigradedAlgebra F) : F ∈ Q.bigradedAlgebra := by
  rw [← AddMonoidAlgebra.sum_coeff_single F]
  unfold Finsupp.sum
  exact Subalgebra.sum_mem _ fun ν _ =>
    Q.bigradedMonomial_mem (mem_gradedPiece_of_isIntegral_single hQ (isIntegral_single_coeff_of_isIntegral Q hF ν))

end

lemma isArtinianRing_totalRingOfFractions (A K : Type u) [CommRing A] [CommRing K] [Algebra A K]
    [IsNoetherianRing A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K] : IsArtinianRing K := by
  have : IsNoetherianRing K := IsLocalization.isNoetherianRing (nonZeroDivisors A) K inferInstance
  have : IsReduced K := isReduced_localizationPreserves (nonZeroDivisors A) K inferInstance
  have : IsFractionRing K K := IsFractionRing.idem A K
  have : Ring.KrullDimLE 0 K := by
    rw [Ring.krullDimLE_zero_iff]
    intro P hP
    obtain ⟨m, hm, hPm⟩ := Ideal.exists_le_maximal P hP.ne_top
    have hass := Ideal.IsMaximal.mem_associatedPrimes_of_isFractionRing (A := K) m
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hass
    obtain ⟨_, x, hx⟩ := hass
    have hxm : ∀ y, y ∈ m ↔ y * x = 0 := by
      intro y; rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
    have hxP : x ∉ P := fun h => by
      have hxx : x * x = 0 := (hxm x).1 (hPm h)
      have hx0 : x = 0 := IsReduced.eq_zero x ⟨2, by rw [sq]; exact hxx⟩
      exact hm.ne_top (eq_top_iff.mpr fun y _ => (hxm y).2 (by rw [hx0, mul_zero]))
    have hmP : m ≤ P := fun y hy =>
      (hP.mem_or_mem (show y * x ∈ P by rw [(hxm y).1 hy]; exact P.zero_mem)).resolve_right hxP
    exact (le_antisymm hPm hmP) ▸ hm
  exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

section

open scoped Classical

variable {K : Type u} [CommRing K] [IsArtinianRing K] [IsReduced K]

noncomputable def primitiveIdempotent (m : MaximalSpectrum K) : K := (IsArtinianRing.equivPi K).symm
  (Pi.single (M := fun m : MaximalSpectrum K => K ⧸ m.asIdeal) m 1)

lemma equivPi_primitiveIdempotent (m m' : MaximalSpectrum K) :
    IsArtinianRing.equivPi K (primitiveIdempotent m) m' =
      Pi.single (M := fun m : MaximalSpectrum K => K ⧸ m.asIdeal) m 1 m' := by
  rw [primitiveIdempotent, AlgEquiv.apply_symm_apply]

lemma primitiveIdempotent_mul_self (m : MaximalSpectrum K) : primitiveIdempotent m * primitiveIdempotent m = primitiveIdempotent m := by
  apply (IsArtinianRing.equivPi K).injective
  ext m'
  rw [map_mul, Pi.mul_apply, equivPi_primitiveIdempotent]
  by_cases h : m' = m
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

lemma sum_primitiveIdempotent [Fintype (MaximalSpectrum K)] : ∑ m, primitiveIdempotent m = (1 : K) := by
  apply (IsArtinianRing.equivPi K).injective
  ext m'
  rw [map_sum, Finset.sum_apply, map_one, Pi.one_apply]
  simp only [equivPi_primitiveIdempotent]
  rw [Finset.sum_eq_single m']
  · simp
  · intro b _ hb; exact Pi.single_eq_of_ne (Ne.symm hb) _
  · simp

lemma quotient_mk_primitiveIdempotent (m : MaximalSpectrum K) : Ideal.Quotient.mk m.asIdeal (primitiveIdempotent m) = 1 := by
  have := equivPi_primitiveIdempotent m m
  rw [IsArtinianRing.equivPi_apply] at this
  simpa using this

lemma primitiveIdempotent_mul_eq_zero (m : MaximalSpectrum K) {y : K} (hy : Ideal.Quotient.mk m.asIdeal y = 0) :
    primitiveIdempotent m * y = 0 := by
  apply (IsArtinianRing.equivPi K).injective
  ext m'
  rw [map_mul, Pi.mul_apply, equivPi_primitiveIdempotent, map_zero, Pi.zero_apply]
  by_cases h : m' = m
  · subst h; rw [IsArtinianRing.equivPi_apply]; simp [hy]
  · rw [Pi.single_eq_of_ne (M := fun m : MaximalSpectrum K => K ⧸ m.asIdeal) h, zero_mul]

variable (K) in
noncomputable def residueBigradingHom (m : MaximalSpectrum K) :
    AddMonoidAlgebra K (ℕ × ℕ) →ₐ[K] (K ⧸ m.asIdeal)[X][X] :=
  AddMonoidAlgebra.lift K _ (ℕ × ℕ)
    { toFun := fun a : Multiplicative (ℕ × ℕ) =>
        C (X ^ (Multiplicative.toAdd a).1) * X ^ (Multiplicative.toAdd a).2
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, pow_add, map_mul]; ring }

lemma residueBigradingHom_single (m : MaximalSpectrum K) (ν : ℕ × ℕ) (x : K) :
    residueBigradingHom K m (AddMonoidAlgebra.single ν x) =
      C (C (Ideal.Quotient.mk m.asIdeal x) * X ^ ν.1) * X ^ ν.2 := by
  rw [residueBigradingHom, AddMonoidAlgebra.lift_single]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [← smul_mul_assoc, smul_C, Algebra.smul_def, Polynomial.algebraMap_apply,
    Ideal.Quotient.algebraMap_eq]

lemma residueBigradingHom_coeff (m : MaximalSpectrum K) (F : AddMonoidAlgebra K (ℕ × ℕ)) (a b : ℕ) :
    ((residueBigradingHom K m F).coeff b).coeff a = Ideal.Quotient.mk m.asIdeal (F.coeff (a, b)) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F H hF hH => simp [map_add, hF, hH]
  | single ν x =>
    obtain ⟨ν₁, ν₂⟩ := ν
    rw [residueBigradingHom_single, coeff_C_mul_X_pow]
    by_cases hb : b = ν₂
    · by_cases ha : a = ν₁
      · subst ha hb; simp
      · simp [hb, ha, AddMonoidAlgebra.coeff_single]
    · simp [hb, AddMonoidAlgebra.coeff_single]

lemma residueBigradingHom_surjective (m : MaximalSpectrum K) : Function.Surjective (residueBigradingHom K m) := by
  intro z
  induction z using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨F, rfl⟩ := hp; obtain ⟨H, rfl⟩ := hq; exact ⟨F + H, map_add _ _ _⟩
  | monomial b q =>
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨F, hF⟩ := hp; obtain ⟨H, hH⟩ := hq
      exact ⟨F + H, by rw [map_add, hF, hH, map_add]⟩
    | monomial a d =>
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective d
      refine ⟨AddMonoidAlgebra.single (a, b) y, ?_⟩
      rw [residueBigradingHom_single, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial]

lemma residueBigradingHom_primitiveIdempotent (m : MaximalSpectrum K) : residueBigradingHom K m (AddMonoidAlgebra.single 0 (primitiveIdempotent m)) = 1 := by
  rw [residueBigradingHom_single, quotient_mk_primitiveIdempotent]; simp

lemma single_primitiveIdempotent_mul_eq_zero (m : MaximalSpectrum K) {F : AddMonoidAlgebra K (ℕ × ℕ)}
    (hF : residueBigradingHom K m F = 0) : AddMonoidAlgebra.single 0 (primitiveIdempotent m) * F = 0 := by
  ext ν
  rw [AddMonoidAlgebra.coeff_single_zero_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  apply primitiveIdempotent_mul_eq_zero
  rw [← residueBigradingHom_coeff, hF]; simp

end

section

open scoped Classical

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsArtinianRing K] [IsReduced K]

lemma primitiveIdempotent_mem_gradedPiece_zero {Q : BigradedData A K} {𝔠 IS : Ideal A} (hQ : IsReesData Q 𝔠 IS) (m : MaximalSpectrum K) :
    primitiveIdempotent m ∈ Q.piece 0 := by
  have h : primitiveIdempotent m ∈ (Q.piece 0 : Set K) := by
    rw [hQ.2 0]
    refine ⟨1, fun i => if i = 1 then -1 else 0, fun i => ?_, ?_⟩
    · rw [show (𝔠 ^ ((0 : ℕ × ℕ).1 + (0 : ℕ × ℕ).2) * IS ^ (0 : ℕ × ℕ).2) = ⊤ by simp, Ideal.top_pow]
      exact Submodule.mem_top (R := A) (M := A)
    · simp [Finset.sum_range_succ, sq, primitiveIdempotent_mul_self]
  exact h

theorem localization_isDomain_and_isIntegrallyClosed {Q : BigradedData A K} {𝔠 IS : Ideal A} (hQ : IsReesData Q 𝔠 IS)
    (p : Ideal Q.bigradedAlgebra) [hp : p.IsPrime] (L : Type u) [CommRing L] [Algebra Q.bigradedAlgebra L]
    [IsLocalization.AtPrime L p] : IsDomain L ∧ IsIntegrallyClosed L := by
  have : Fintype (MaximalSpectrum K) := Fintype.ofFinite _
  have hE : ∀ m, AddMonoidAlgebra.single 0 (primitiveIdempotent m) ∈ Q.bigradedAlgebra := fun m => Q.bigradedMonomial_mem (primitiveIdempotent_mem_gradedPiece_zero hQ m)
  obtain ⟨m, hm⟩ : ∃ m, (⟨_, hE m⟩ : Q.bigradedAlgebra) ∉ p := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hp.ne_top
    rw [Ideal.eq_top_iff_one]
    have hs : ∑ m : MaximalSpectrum K, AddMonoidAlgebra.single (0 : ℕ × ℕ) (primitiveIdempotent m) =
        AddMonoidAlgebra.single 0 (∑ m : MaximalSpectrum K, primitiveIdempotent m) :=
      (map_sum (AddMonoidAlgebra.singleAddHom (0 : ℕ × ℕ)) _ _).symm
    have h1 : (1 : Q.bigradedAlgebra) = ∑ m, ⟨_, hE m⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, hs, sum_primitiveIdempotent (K := K), OneMemClass.coe_one, AddMonoidAlgebra.one_def]
    rw [h1]; exact Ideal.sum_mem _ fun m _ => h m
  have := m.isMaximal
  let : Field (K ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  let sE : Q.bigradedAlgebra := ⟨_, hE m⟩
  let Φ : Q.bigradedAlgebra →+* (K ⧸ m.asIdeal)[X][X] := (residueBigradingHom K m).toRingHom.comp Q.bigradedAlgebra.val.toRingHom
  have hΦ : ∀ s : Q.bigradedAlgebra, Φ s = residueBigradingHom K m s := fun _ => rfl
  have hker : ∀ s : Q.bigradedAlgebra, Φ s = 0 → sE * s = 0 := fun s hs =>
    Subtype.ext (single_primitiveIdempotent_mul_eq_zero m hs)
  have hne : ∀ t ∈ p.primeCompl, Φ t ≠ 0 := fun t ht h0 =>
    ht ((hp.mem_or_mem (show sE * t ∈ p by rw [hker t h0]; exact p.zero_mem)).resolve_left hm)
  have KP : ∀ z, Φ.IsIntegralElem z → ∃ s, Φ s = z := by
    rintro z ⟨q, hq, hqz⟩
    obtain ⟨F, rfl⟩ := residueBigradingHom_surjective m z
    have hdeg : q.natDegree ≠ 0 := by
      intro h0
      rw [Polynomial.eq_one_of_monic_natDegree_zero hq h0, eval₂_one] at hqz
      exact one_ne_zero hqz
    have h1 : residueBigradingHom K m (eval₂ Q.bigradedAlgebra.val.toRingHom F q) = 0 := by
      rw [← hqz]; exact Polynomial.hom_eval₂ q _ (residueBigradingHom K m).toRingHom F
    have hint : IsIntegral Q.bigradedAlgebra (AddMonoidAlgebra.single 0 (primitiveIdempotent m) * F) := by
      refine ⟨scaleRoots q sE, (monic_scaleRoots_iff sE).mpr hq, ?_⟩
      have h2 := scaleRoots_eval₂_mul (p := q) (algebraMap Q.bigradedAlgebra (AddMonoidAlgebra K (ℕ × ℕ))) F sE
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hdeg
      rw [hk, pow_succ, mul_assoc] at h2
      refine h2.trans ?_
      have h3 : (algebraMap Q.bigradedAlgebra (AddMonoidAlgebra K (ℕ × ℕ))) sE *
          eval₂ (algebraMap Q.bigradedAlgebra (AddMonoidAlgebra K (ℕ × ℕ))) F q = 0 :=
        single_primitiveIdempotent_mul_eq_zero m h1
      rw [h3, mul_zero]
    refine ⟨⟨_, mem_subalgebra_of_isIntegral hQ hint⟩, ?_⟩
    rw [hΦ]
    change residueBigradingHom K m (AddMonoidAlgebra.single 0 (primitiveIdempotent m) * F) = _
    rw [map_mul, residueBigradingHom_primitiveIdempotent, one_mul]
  let : Algebra Q.bigradedAlgebra (K ⧸ m.asIdeal)[X][X] := Φ.toAlgebra
  let W : Submonoid (K ⧸ m.asIdeal)[X][X] := p.primeCompl.map Φ
  have hW : W ≤ nonZeroDivisors (K ⧸ m.asIdeal)[X][X] := by
    rintro _ ⟨t, ht, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (hne t ht)
  let S := Localization W
  have : IsDomain S := IsLocalization.isDomain_localization hW
  have : IsIntegrallyClosed S := isIntegrallyClosed_of_isLocalization S W hW
  have hWle : p.primeCompl ≤ W.comap (algebraMap Q.bigradedAlgebra (K ⧸ m.asIdeal)[X][X]) :=
    fun t ht => ⟨t, ht, rfl⟩
  let ℓ : L →+* S :=
    IsLocalization.map (M := p.primeCompl) S (algebraMap Q.bigradedAlgebra (K ⧸ m.asIdeal)[X][X]) hWle
  have hℓ : Function.Injective ℓ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
    rw [IsLocalization.map_mk', IsLocalization.mk'_eq_zero_iff] at hx
    obtain ⟨⟨w, hw⟩, hw0⟩ := hx
    have hs : Φ s = 0 := (mul_eq_zero.mp hw0).resolve_left (nonZeroDivisors.ne_zero (hW hw))
    rw [IsLocalization.mk'_eq_zero_iff]
    exact ⟨⟨sE, hm⟩, hker s hs⟩
  have : IsDomain L := Function.Injective.isDomain ℓ hℓ
  letI aLS : Algebra L S := ℓ.toAlgebra
  let aQS : Algebra Q.bigradedAlgebra S := inferInstance
  letI : Algebra Q.bigradedAlgebra S := aQS
  letI : SMul Q.bigradedAlgebra S := aQS.toSMul
  letI : Module Q.bigradedAlgebra S := aQS.toModule
  let aQL : Algebra Q.bigradedAlgebra L := inferInstance
  letI : @IsScalarTower Q.bigradedAlgebra L S aQL.toSMul aLS.toSMul aQS.toSMul :=
    @IsScalarTower.of_algebraMap_eq Q.bigradedAlgebra L S _ _ _ aQL aLS aQS (fun x => by
      change algebraMap Q.bigradedAlgebra S x = ℓ (algebraMap Q.bigradedAlgebra L x)
      rw [IsLocalization.map_eq,
        IsScalarTower.algebraMap_apply Q.bigradedAlgebra (K ⧸ m.asIdeal)[X][X] S])
  have : FaithfulSMul L S := (faithfulSMul_iff_algebraMap_injective L S).mpr hℓ
  have : IsIntegrallyClosedIn L S := by
    refine isIntegrallyClosedIn_iff.mpr ⟨hℓ, fun {x} hx => ?_⟩
    obtain ⟨⟨t, ht⟩, htx⟩ := hx.exists_multiple_integral_of_isLocalization p.primeCompl x
    obtain ⟨⟨y, ⟨w, hw⟩⟩, rfl⟩ := IsLocalization.mk'_surjective W x
    obtain ⟨t', ht', rfl⟩ := hw
    dsimp only at htx
    have hz : IsIntegral Q.bigradedAlgebra (algebraMap (K ⧸ m.asIdeal)[X][X] S (Φ t * y)) := by
      have h4 := htx.mul (isIntegral_algebraMap (R := Q.bigradedAlgebra) (A := S) (x := t'))
      rw [Submonoid.smul_def, Algebra.smul_def] at h4
      have hspec := IsLocalization.mk'_spec S y (⟨Φ t', ⟨t', ht', rfl⟩⟩ : W)
      change _ * algebraMap _ S (Φ t') = _ at hspec
      have heq : algebraMap (K ⧸ m.asIdeal)[X][X] S (Φ t * y) =
          algebraMap Q.bigradedAlgebra S t * IsLocalization.mk' S y (⟨Φ t', ⟨t', ht', rfl⟩⟩ : W) *
            algebraMap Q.bigradedAlgebra S t' := by
        rw [IsScalarTower.algebraMap_apply Q.bigradedAlgebra (K ⧸ m.asIdeal)[X][X] S t,
          IsScalarTower.algebraMap_apply Q.bigradedAlgebra (K ⧸ m.asIdeal)[X][X] S t', mul_assoc]
        change _ = _ * (_ * algebraMap _ S (Φ t'))
        rw [hspec, map_mul]
        rfl
      rw [heq]; exact h4
    have hz' : IsIntegral Q.bigradedAlgebra (Φ t * y) :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom Q.bigradedAlgebra (K ⧸ m.asIdeal)[X][X] S)
        (IsLocalization.injective S hW)).mp hz
    obtain ⟨s, hs⟩ := KP _ hz'
    refine ⟨IsLocalization.mk' L s (⟨t * t', p.primeCompl.mul_mem ht ht'⟩ : p.primeCompl), ?_⟩
    rw [RingHom.algebraMap_toAlgebra, IsLocalization.map_mk', IsLocalization.mk'_eq_iff_eq_mul]
    have hspec := IsLocalization.mk'_spec S y (⟨Φ t', ⟨t', ht', rfl⟩⟩ : W)
    change algebraMap _ S (Φ s) = _ * algebraMap _ S (Φ (t * t'))
    change _ * algebraMap _ S (Φ t') = _ at hspec
    rw [hs, map_mul Φ, map_mul, map_mul, mul_left_comm, hspec]
  exact ⟨inferInstance, IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn L S⟩

end

theorem normalBirees_isNormal : ReesNormality.{u} := by
  intro k _ A K _ _ _ _ _ _ _ 𝔠 IS Q hQ n n' m₁ m₂ h₁ h₂ P _
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsArtinianRing K := isArtinianRing_totalRingOfFractions A K
  have : IsReduced K := isReduced_localizationPreserves (nonZeroDivisors A) K inferInstance
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (Submonoid.powers (Q.generator h₁ * Q.generator h₂)) (Localization.AtPrime P) P
  exact localization_isDomain_and_isIntegrallyClosed hQ (P.comap (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂))) (Localization.AtPrime P)

theorem normalBirees_exists_and_normal : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesDataExists.{u} ∧ Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesNormality.{u} :=
  ⟨normalBirees_exists, normalBirees_isNormal⟩

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
