import Foliation.Curves.LocalToGlobal.KummerRootsInertia
import Foliation.Curves.LocalToGlobal.LocalGradedRing

namespace Foliation.Curves.LocalToGlobal

universe uk uK uL

open LocalToGlobal DirectSum

section Gr

variable {k : Type uk} {K : Type uK} {L : Type uL} [Field k] [CharZero k] [Field K] [Field L] [Algebra k L] [Algebra K L]
  [Algebra k K] [IsScalarTower k K L]

variable (K) in

noncomputable def kummerIntegralClosure (O : Subalgebra k L) {r : ℕ} (n : Fin r → L) : Subalgebra k L :=
  (integralClosure O L).restrictScalars k ⊓
    ((IntermediateField.adjoin K (Set.range n)).restrictScalars k).toSubalgebra

theorem mem_kummerIntegralClosure {O : Subalgebra k L} {r : ℕ} {n : Fin r → L} {x : L} :
    x ∈ kummerIntegralClosure K O n ↔ x ∈ IntermediateField.adjoin K (Set.range n) ∧ IsIntegral O x := by
  simp [kummerIntegralClosure, mem_integralClosure_iff, and_comm]

structure IsKummerGradingDatum (m : ℕ) {r : ℕ} (n : Fin r → L) (I : Subgroup (L ≃ₐ[K] L)) (O : Subalgebra k L) :
    Prop where
  one_le : 1 ≤ m
  ne_zero : ∀ i, n i ≠ 0
  pow_mem_range : ∀ i, ∃ g : K, n i ^ m = algebraMap K L g
  fixesRootsOfUnity : ∀ σ ∈ I, FixesRootsOfUnity m σ

  kummerMonomial_mem_range : ∀ a ∈ kummerCharacterKernel ne_zero I, kummerMonomial n a ∈ Set.range (algebraMap K L)
  subset_range_algebraMap : ∀ x ∈ O, x ∈ Set.range (algebraMap K L)

variable {m r : ℕ} {O : Subalgebra k L} {n : Fin r → L} {I : Subgroup (L ≃ₐ[K] L)}

abbrev KummerLatticeQuotient (hn0 : ∀ i, n i ≠ 0) (I : Subgroup (L ≃ₐ[K] L)) := (Fin r → ℤ) ⧸ kummerCharacterKernel hn0 I

abbrev KummerGradingGroup (hn0 : ∀ i, n i ≠ 0) (I : Subgroup (L ≃ₐ[K] L)) : Type uL := ULift.{uL} (KummerLatticeQuotient hn0 I)

theorem chi_pow_eq_one (H : IsKummerGradingDatum m n I O) (σ : L ≃ₐ[K] L) (a : Fin r → ℤ) : kummerCharacter n σ a ^ m = 1 := by
  rw [kummerCharacter, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← zpow_natCast, ← zpow_mul, _root_.mul_comm, zpow_mul, zpow_natCast, kummerRootRatio_pow_eq_one m H.ne_zero H.pow_mem_range, one_zpow]

theorem natCast_smul_mem_kummerCharacterKernel (H : IsKummerGradingDatum m n I O) (a : Fin r → ℤ) : (m : ℤ) • a ∈ kummerCharacterKernel H.ne_zero I := by
  intro σ _
  have : kummerCharacter n σ ((m : ℤ) • a) = kummerCharacter n σ a ^ m := by
    simp only [kummerCharacter, Pi.smul_apply, smul_eq_mul, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_mul, _root_.mul_comm]
  rw [this, chi_pow_eq_one H]

theorem finite_kummerGradingGroup (H : IsKummerGradingDatum m n I O) : Finite (KummerGradingGroup H.ne_zero I) := by
  have hm0 : (0 : ℤ) < m := by exact_mod_cast H.one_le
  refine Finite.of_surjective (fun f : Fin r → Fin m => ULift.up (QuotientAddGroup.mk (fun i => ((f i : ℕ) : ℤ)) :
    KummerLatticeQuotient H.ne_zero I)) ?_
  rintro ⟨⟨a⟩⟩
  refine ⟨fun i => ⟨(a i % m).toNat, by
    have h1 := Int.emod_nonneg (a i) hm0.ne'
    have h2 := Int.emod_lt_of_pos (a i) hm0
    omega⟩, ?_⟩
  refine ULift.ext ?_
  show (QuotientAddGroup.mk _ : KummerLatticeQuotient H.ne_zero I) = QuotientAddGroup.mk a
  rw [QuotientAddGroup.eq]
  have e : -(fun i => (((a i % m).toNat : ℕ) : ℤ)) + a = (m : ℤ) • (fun i => a i / m) := by
    funext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := Int.emod_nonneg (a i) hm0.ne'
    have h3 := Int.mul_ediv_add_emod (a i) m
    rw [Int.toNat_of_nonneg h1]
    linarith
  rw [e]
  exact natCast_smul_mem_kummerCharacterKernel H _

noncomputable instance instFintypeKummerGradingGroup (H : IsKummerGradingDatum m n I O) : Fintype (KummerGradingGroup H.ne_zero I) :=
  @Fintype.ofFinite _ (finite_kummerGradingGroup H)

variable (K O n) in

def kummerGradingPiece {Ξ : Type*} (rep : Ξ → (Fin r → ℤ)) (χ : Ξ) : AddSubgroup (kummerIntegralClosure K O n) where
  carrier := {x | ∃ c : K, (x : L) = algebraMap K L c * kummerMonomial n (rep χ)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, by simp only [Subalgebra.coe_add, hc, hd, map_add]; ring⟩
  neg_mem' := by
    rintro x ⟨c, hc⟩
    exact ⟨-c, by simp only [Subalgebra.coe_neg, hc, map_neg]; ring⟩

theorem mem_kummerGradingPiece {Ξ : Type*} {rep : Ξ → (Fin r → ℤ)} {χ : Ξ} {x : kummerIntegralClosure K O n} :
    x ∈ kummerGradingPiece K O n rep χ ↔ ∃ c : K, (x : L) = algebraMap K L c * kummerMonomial n (rep χ) := Iff.rfl

variable (n) in

noncomputable def characterProjector (I : Subgroup (L ≃ₐ[K] L)) [Fintype I] (a : Fin r → ℤ) : L →+ L :=
  ∑ σ : I, (AddMonoidHom.mulLeft (((Fintype.card I : ℕ) : L)⁻¹ * (kummerCharacter n (σ : L ≃ₐ[K] L) a)⁻¹)).comp
    ((σ : L ≃ₐ[K] L) : L →+ L)

theorem characterProjector_apply [Fintype I] (a : Fin r → ℤ) (y : L) :
    characterProjector n I a y = ∑ σ : I, (((Fintype.card I : ℕ) : L)⁻¹ * (kummerCharacter n (σ : L ≃ₐ[K] L) a)⁻¹) *
      (σ : L ≃ₐ[K] L) y := by
  simp [characterProjector]

open Classical in

theorem characterProjector_algebraMap_mul_kummerMonomial (H : IsKummerGradingDatum m n I O) [Fintype I] (a b : Fin r → ℤ) (c : K) :
    characterProjector n I a (algebraMap K L c * kummerMonomial n b) =
      if b + -a ∈ kummerCharacterKernel H.ne_zero I then algebraMap K L c * kummerMonomial n b else 0 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  rw [characterProjector_apply]
  have e : ∀ σ : I, (((Fintype.card I : ℕ) : L)⁻¹ * (kummerCharacter n (σ : L ≃ₐ[K] L) a)⁻¹) *
      (σ : L ≃ₐ[K] L) (algebraMap K L c * kummerMonomial n b) =
      ((Fintype.card I : ℕ) : L)⁻¹ * (algebraMap K L c * kummerMonomial n b) *
        kummerCharacter n (σ : L ≃ₐ[K] L) (b + -a) := by
    intro σ
    rw [map_mul, AlgEquiv.commutes, map_kummerMonomial H.ne_zero, kummerCharacter_add H.ne_zero, kummerCharacter_neg]
    ring
  rw [Finset.sum_congr rfl fun σ _ => e σ, ← Finset.mul_sum, sum_kummerCharacter_eq m H.ne_zero H.pow_mem_range I H.fixesRootsOfUnity]
  split_ifs
  · rw [_root_.mul_comm, ← _root_.mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), _root_.one_mul]
  · rw [mul_zero]

def galoisAlgHomOver (H : IsKummerGradingDatum m n I O) (σ : L ≃ₐ[K] L) : L →ₐ[O] L :=
  { (σ : L →+* L) with
    commutes' := fun o => by
      obtain ⟨c, hc⟩ := H.subset_range_algebraMap o o.2
      show σ (o : L) = (o : L)
      rw [← hc, AlgEquiv.commutes] }

theorem inv_card_inertia_mem [Fintype I] : ((Fintype.card I : ℕ) : L)⁻¹ ∈ O := by
  have e : ((Fintype.card I : ℕ) : L)⁻¹ = algebraMap k L ((Fintype.card I : ℕ) : k)⁻¹ := by
    rw [map_inv₀, map_natCast]
  rw [e]; exact O.algebraMap_mem _

theorem isIntegral_characterProjector (H : IsKummerGradingDatum m n I O) [Fintype I] (a : Fin r → ℤ) {x : L} (hx : IsIntegral O x) :
    IsIntegral O (characterProjector n I a x) := by
  rw [characterProjector_apply]
  refine IsIntegral.sum _ fun σ _ => IsIntegral.mul (IsIntegral.mul ?_ ?_) ?_
  · exact isIntegral_algebraMap (x := (⟨_, inv_card_inertia_mem⟩ : O))
  · refine IsIntegral.of_pow (by have := H.one_le; omega : 0 < m) ?_
    rw [inv_pow, chi_pow_eq_one H, inv_one]; exact isIntegral_one
  · exact IsIntegral.map (galoisAlgHomOver H σ) hx

theorem sub_rep_mem_kummerCharacterKernel_iff (H : IsKummerGradingDatum m n I O) {rep : KummerGradingGroup H.ne_zero I → (Fin r → ℤ)}
    (hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero I) = χ.down) (χ ψ : KummerGradingGroup H.ne_zero I) :
    rep ψ + -rep χ ∈ kummerCharacterKernel H.ne_zero I ↔ ψ = χ := by
  have e1 : ψ = χ ↔ (QuotientAddGroup.mk (rep ψ) : KummerLatticeQuotient H.ne_zero I) = QuotientAddGroup.mk (rep χ) := by
    rw [hrep, hrep, ULift.ext_iff]
  rw [e1, QuotientAddGroup.eq]
  have e2 : -rep ψ + rep χ = -(rep ψ + -rep χ) := by abel
  rw [e2, neg_mem_iff]

open Classical in

theorem characterProjector_of_mem_kummerGradingPiece (H : IsKummerGradingDatum m n I O) [Fintype I] {rep : KummerGradingGroup H.ne_zero I → (Fin r → ℤ)}
    (hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero I) = χ.down) {χ ψ : KummerGradingGroup H.ne_zero I}
    {x : kummerIntegralClosure K O n} (hx : x ∈ kummerGradingPiece K O n rep ψ) :
    characterProjector n I (rep χ) x = if ψ = χ then (x : L) else 0 := by
  obtain ⟨c, hc⟩ := hx
  rw [hc, characterProjector_algebraMap_mul_kummerMonomial H]
  simp only [sub_rep_mem_kummerCharacterKernel_iff H hrep]

theorem sum_characterProjector_eq (H : IsKummerGradingDatum m n I O) [Fintype I] {rep : KummerGradingGroup H.ne_zero I → (Fin r → ℤ)}
    (hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero I) = χ.down) (x : kummerIntegralClosure K O n) :
    (∀ χ, ∃ c : K, characterProjector n I (rep χ) x = algebraMap K L c * kummerMonomial n (rep χ)) ∧
      @Finset.sum _ _ _ (@Finset.univ _ (instFintypeKummerGradingGroup H)) (fun χ => characterProjector n I (rep χ) x) = (x : L) := by
  letI := instFintypeKummerGradingGroup H
  have hx := (mem_kummerIntegralClosure.mp x.2).1
  have hspan := span_kummerMonomial_reps_eq_adjoin m H.one_le H.ne_zero H.pow_mem_range I H.kummerMonomial_mem_range (fun q => rep ⟨q⟩) (fun q => hrep ⟨q⟩)
  have hx' : (x : L) ∈ Submodule.span K (Set.range fun q => kummerMonomial n (rep ⟨q⟩)) := by
    rw [hspan]; exact hx
  letI : Fintype (KummerLatticeQuotient H.ne_zero I) := Fintype.ofEquiv _ Equiv.ulift
  obtain ⟨c0, hc0⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx'
  set c : KummerGradingGroup H.ne_zero I → K := fun χ => c0 χ.down with hcdef
  have hc : ∑ χ : KummerGradingGroup H.ne_zero I, c χ • kummerMonomial n (rep χ) = (x : L) := by
    rw [← hc0]; exact Fintype.sum_equiv Equiv.ulift _ _ (fun _ => rfl)
  have hp : ∀ χ, characterProjector n I (rep χ) x = algebraMap K L (c χ) * kummerMonomial n (rep χ) := by
    intro χ
    rw [← hc, map_sum]
    simp_rw [Algebra.smul_def]
    rw [Finset.sum_eq_single χ]
    · rw [characterProjector_algebraMap_mul_kummerMonomial H, if_pos ((sub_rep_mem_kummerCharacterKernel_iff H hrep χ χ).mpr rfl)]
    · intro ψ _ hψ
      rw [characterProjector_algebraMap_mul_kummerMonomial H, if_neg (fun h => hψ ((sub_rep_mem_kummerCharacterKernel_iff H hrep χ ψ).mp h))]
    · intro h; exact absurd (Finset.mem_univ χ) h
  refine ⟨fun χ => ⟨c χ, hp χ⟩, ?_⟩
  simp_rw [hp, ← Algebra.smul_def]
  exact hc

noncomputable instance instDecidableEqKummerGradingGroup (hn0 : ∀ i, n i ≠ 0) (I : Subgroup (L ≃ₐ[K] L)) : DecidableEq (KummerGradingGroup hn0 I) :=
  Classical.decEq _

theorem characterProjector_mem_kummerIntegralClosure (H : IsKummerGradingDatum m n I O) [Fintype I] {rep : KummerGradingGroup H.ne_zero I → (Fin r → ℤ)}
    (hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero I) = χ.down) (x : kummerIntegralClosure K O n) (χ : KummerGradingGroup H.ne_zero I) :
    characterProjector n I (rep χ) x ∈ kummerIntegralClosure K O n := by
  obtain ⟨c, hc⟩ := (sum_characterProjector_eq H hrep x).1 χ
  refine mem_kummerIntegralClosure.mpr ⟨?_, isIntegral_characterProjector H _ (mem_kummerIntegralClosure.mp x.2).2⟩
  rw [hc]
  exact mul_mem (IntermediateField.algebraMap_mem _ _)
    (prod_mem fun i _ => zpow_mem (IntermediateField.subset_adjoin K _ (Set.mem_range_self i)) _)

theorem characterProjector_coe_directSum (H : IsKummerGradingDatum m n I O) [Fintype I] {rep : KummerGradingGroup H.ne_zero I → (Fin r → ℤ)}
    (hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero I) = χ.down) (χ : KummerGradingGroup H.ne_zero I)
    (z : ⨁ ψ, kummerGradingPiece K O n rep ψ) :
    characterProjector n I (rep χ) ((DirectSum.coeAddMonoidHom (kummerGradingPiece K O n rep) z : kummerIntegralClosure K O n) : L) =
      ((z χ : kummerIntegralClosure K O n) : L) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of ψ y =>
    rw [DirectSum.coeAddMonoidHom_of, characterProjector_of_mem_kummerGradingPiece H hrep y.2]
    by_cases h : ψ = χ
    · subst h; simp
    · rw [if_neg h, DirectSum.of_apply, dif_neg h]; simp
  | add z w hz hw => simp only [map_add, Subalgebra.coe_add, DirectSum.add_apply, AddSubgroup.coe_add, hz, hw]

theorem isInternal_kummerGradingPiece (H : IsKummerGradingDatum m n I O) [Fintype I] {rep : KummerGradingGroup H.ne_zero I → (Fin r → ℤ)}
    (hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero I) = χ.down) :
    DirectSum.IsInternal (kummerGradingPiece K O n rep) := by
  letI := instFintypeKummerGradingGroup H
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    ext χ
    have := characterProjector_coe_directSum H hrep χ z
    rw [hz] at this
    simp only [ZeroMemClass.coe_zero, map_zero] at this
    simp only [DirectSum.zero_apply, ZeroMemClass.coe_zero]
    exact_mod_cast this.symm
  · intro x
    refine ⟨∑ χ, DirectSum.of (fun ψ => kummerGradingPiece K O n rep ψ) χ
      ⟨⟨characterProjector n I (rep χ) x, characterProjector_mem_kummerIntegralClosure H hrep x χ⟩, (sum_characterProjector_eq H hrep x).1 χ⟩, ?_⟩
    apply Subtype.ext
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (sum_characterProjector_eq H hrep x).2

theorem gradedMonoid_kummerGradingPiece (H : IsKummerGradingDatum m n I O) {rep : KummerGradingGroup H.ne_zero I → (Fin r → ℤ)}
    (hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero I) = χ.down) :
    SetLike.GradedMonoid (kummerGradingPiece K O n rep) where
  one_mem := by
    have h0 : rep 0 ∈ kummerCharacterKernel H.ne_zero I := (QuotientAddGroup.eq_zero_iff _).mp (hrep 0)
    obtain ⟨g, hg⟩ := H.kummerMonomial_mem_range _ h0
    have hg0 : g ≠ 0 := by
      rintro rfl; rw [map_zero] at hg; exact kummerMonomial_ne_zero H.ne_zero _ hg.symm
    refine ⟨g⁻¹, ?_⟩
    rw [← hg, ← map_mul, inv_mul_cancel₀ hg0, map_one]; rfl
  mul_mem := by
    intro χ ψ x y ⟨c, hc⟩ ⟨d, hd⟩
    have hd' : rep χ + rep ψ + -rep (χ + ψ) ∈ kummerCharacterKernel H.ne_zero I := by
      rw [← QuotientAddGroup.eq_zero_iff]
      simp only [QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg, hrep, ULift.add_down]
      abel
    obtain ⟨g, hg⟩ := H.kummerMonomial_mem_range _ hd'
    refine ⟨c * d * g, ?_⟩
    have e : rep χ + rep ψ = (rep χ + rep ψ + -rep (χ + ψ)) + rep (χ + ψ) := by abel
    simp only [Subalgebra.coe_mul, hc, hd, map_mul]
    rw [mul_mul_mul_comm, ← kummerMonomial_add H.ne_zero, e, kummerMonomial_add H.ne_zero, ← hg]
    ring

@[reducible] noncomputable def kummerGradedRing (H : IsKummerGradingDatum m n I O) [Fintype I] {rep : KummerGradingGroup H.ne_zero I → (Fin r → ℤ)}
    (hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero I) = χ.down) : GradedRing (kummerGradingPiece K O n rep) :=
  { gradedMonoid_kummerGradingPiece H hrep, (isInternal_kummerGradingPiece H hrep).chooseDecomposition with }

theorem mem_kummerGradingPiece_zero_iff (H : IsKummerGradingDatum m n I O) {rep : KummerGradingGroup H.ne_zero I → (Fin r → ℤ)}
    (hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero I) = χ.down)
    (hOnorm : ∀ c : K, IsIntegral O (algebraMap K L c) → algebraMap K L c ∈ O) (x : kummerIntegralClosure K O n) :
    x ∈ kummerGradingPiece K O n rep 0 ↔ (x : L) ∈ O := by
  have h0 : rep 0 ∈ kummerCharacterKernel H.ne_zero I := (QuotientAddGroup.eq_zero_iff _).mp (hrep 0)
  obtain ⟨g, hg⟩ := H.kummerMonomial_mem_range _ h0
  have hg0 : g ≠ 0 := by
    rintro rfl; rw [map_zero] at hg; exact kummerMonomial_ne_zero H.ne_zero _ hg.symm
  constructor
  · rintro ⟨c, hc⟩
    have e : (x : L) = algebraMap K L (c * g) := by rw [hc, map_mul, hg]
    rw [e] at ⊢
    exact hOnorm _ (e ▸ (mem_kummerIntegralClosure.mp x.2).2)
  · intro hx
    obtain ⟨c', hc'⟩ := H.subset_range_algebraMap _ hx
    refine ⟨c' * g⁻¹, ?_⟩
    rw [← hg, ← map_mul, _root_.mul_assoc, inv_mul_cancel₀ hg0, _root_.mul_one, hc']

noncomputable def kummerGradingPieceZeroEquiv (H : IsKummerGradingDatum m n I O) [Fintype I] {rep : KummerGradingGroup H.ne_zero I → (Fin r → ℤ)}
    (hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero I) = χ.down)
    (hOnorm : ∀ c : K, IsIntegral O (algebraMap K L c) → algebraMap K L c ∈ O) :
    letI := kummerGradedRing H hrep
    (kummerGradingPiece K O n rep 0) ≃+* O :=
  letI := kummerGradedRing H hrep
  { toFun := fun y => ⟨((y : kummerIntegralClosure K O n) : L), (mem_kummerGradingPiece_zero_iff H hrep hOnorm _).mp y.2⟩
    invFun := fun z => ⟨⟨(z : L), mem_kummerIntegralClosure.mpr ⟨by
        obtain ⟨c, hc⟩ := H.subset_range_algebraMap _ z.2
        rw [← hc]; exact IntermediateField.algebraMap_mem _ _, isIntegral_algebraMap (x := z)⟩⟩,
      (mem_kummerGradingPiece_zero_iff H hrep hOnorm _).mpr z.2⟩
    left_inv := fun y => rfl
    right_inv := fun z => rfl
    map_mul' := fun y z => rfl
    map_add' := fun y z => rfl }

theorem isLocalRing_kummerGradingPiece_zero (H : IsKummerGradingDatum m n I O) [Fintype I] {rep : KummerGradingGroup H.ne_zero I → (Fin r → ℤ)}
    (hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero I) = χ.down)
    (hOnorm : ∀ c : K, IsIntegral O (algebraMap K L c) → algebraMap K L c ∈ O) [IsLocalRing O] :
    letI := kummerGradedRing H hrep
    IsLocalRing (kummerGradingPiece K O n rep 0) :=
  letI := kummerGradedRing H hrep
  (kummerGradingPieceZeroEquiv H hrep hOnorm).symm.isLocalRing

structure IsInertiaOverring (m : ℕ) (I : Subgroup (L ≃ₐ[K] L)) (O : Subalgebra k L) {r : ℕ} (n : Fin r → L)
    (Ot : Subalgebra k L) : Prop where
  kummerIntegralClosure_le : kummerIntegralClosure K O n ≤ Ot
  hμ : ∀ z : L, z ^ m = 1 → z ∈ Ot
  inertia_sub_hasNoInverseIn : ∀ σ ∈ I, ∀ x ∈ Ot, HasNoInverseIn Ot.toSubring (σ x - x)

theorem hasNonunitHomogeneousPowers_kummerGradedRing (H : IsKummerGradingDatum m n I O) [Fintype I] {rep : KummerGradingGroup H.ne_zero I → (Fin r → ℤ)}
    (hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero I) = χ.down) {Ot : Subalgebra k L}
    (HT : IsInertiaOverring m I O n Ot) :
    letI := kummerGradedRing H hrep
    HasNonunitHomogeneousPowers (kummerGradingPiece K O n rep) m := by
  letI := kummerGradedRing H hrep
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  refine ⟨H.one_le, ?_, ?_⟩
  · rintro ⟨⟨a⟩⟩
    refine ULift.ext ?_
    show (m • (QuotientAddGroup.mk a : KummerLatticeQuotient H.ne_zero I)) = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, ← natCast_zsmul]
    exact natCast_smul_mem_kummerCharacterKernel H a
  · intro χ hχ h hh y hy
    obtain ⟨c, hc⟩ := hh
    have hm0 : (m : L) ≠ 0 := Nat.cast_ne_zero.mpr (by have := H.one_le; omega)
    have hmR : (m : L)⁻¹ ∈ Ot.toSubring := by
      have e : (m : L)⁻¹ = algebraMap k L (m : k)⁻¹ := by rw [map_inv₀, map_natCast]
      rw [e]; exact Ot.algebraMap_mem _
    have hhR : ((h : kummerIntegralClosure K O n) : L) ∈ Ot := HT.kummerIntegralClosure_le h.2
    have hyR : (((y : kummerGradingPiece K O n rep 0) : kummerIntegralClosure K O n) : L) ∈ Ot := HT.kummerIntegralClosure_le (y : kummerIntegralClosure K O n).2
    have hmem := kummerMonomial_unit_mem_of_inertia m H.ne_zero H.pow_mem_range Ot.toSubring hmR hm0 HT.hμ I HT.inertia_sub_hasNoInverseIn c (rep χ)
      (by rw [← hc]; exact hhR) (((h : kummerIntegralClosure K O n) : L) ^ (m - 1) * (((y : kummerGradingPiece K O n rep 0) : kummerIntegralClosure K O n) : L))
      (Ot.mul_mem (Ot.pow_mem hhR _) hyR) (by
        rw [← hc, ← _root_.mul_assoc, ← pow_succ']
        rw [Nat.sub_add_cancel H.one_le]
        have := congrArg (fun z : kummerIntegralClosure K O n => (z : L)) hy
        simpa using this)
    apply hχ
    refine ULift.ext ?_
    rw [← hrep χ]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hmem

theorem isLocalRing_kummerIntegralClosure (H : IsKummerGradingDatum m n I O) [Fintype I] {rep : KummerGradingGroup H.ne_zero I → (Fin r → ℤ)}
    (hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero I) = χ.down)
    (hOnorm : ∀ c : K, IsIntegral O (algebraMap K L c) → algebraMap K L c ∈ O) [IsLocalRing O]
    {Ot : Subalgebra k L} (HT : IsInertiaOverring m I O n Ot) : IsLocalRing (kummerIntegralClosure K O n) :=
  letI := kummerGradedRing H hrep
  haveI := isLocalRing_kummerGradingPiece_zero H hrep hOnorm
  isLocalRing_of_hasNonunitHomogeneousPowers (hasNonunitHomogeneousPowers_kummerGradedRing H hrep HT)

theorem homogeneous_mem_maximalIdeal_kummerIntegralClosure (H : IsKummerGradingDatum m n I O) [Fintype I] {rep : KummerGradingGroup H.ne_zero I → (Fin r → ℤ)}
    (hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero I) = χ.down)
    (hOnorm : ∀ c : K, IsIntegral O (algebraMap K L c) → algebraMap K L c ∈ O) [IsLocalRing O]
    {Ot : Subalgebra k L} (HT : IsInertiaOverring m I O n Ot) [IsLocalRing (kummerIntegralClosure K O n)] :
    ∀ χ ≠ 0, ∀ x ∈ kummerGradingPiece K O n rep χ, x ∈ IsLocalRing.maximalIdeal (kummerIntegralClosure K O n) := by
  letI := kummerGradedRing H hrep
  haveI := isLocalRing_kummerGradingPiece_zero H hrep hOnorm
  intro χ hχ x hx
  exact homogeneous_mem_maximalIdeal_of_ne_zero (hasNonunitHomogeneousPowers_kummerGradedRing H hrep HT) hχ hx

def restrictDerivationToSubalgebra (A : Subalgebra k L) (D : Derivation k L L) (h : ∀ x ∈ A, D x ∈ A) : Derivation k A A where
  toFun x := ⟨D (x : L), h x x.2⟩
  map_add' x y := Subtype.ext (map_add D (x : L) (y : L))
  map_smul' c x := Subtype.ext (D.map_smul c (x : L))
  map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
  leibniz' x y := Subtype.ext (by
    show D ((x : L) * (y : L)) = (x : L) * D (y : L) + (y : L) * D (x : L)
    rw [D.leibniz, smul_eq_mul, smul_eq_mul])

@[simp] theorem restrictDerivationToSubalgebra_apply (A : Subalgebra k L) (D : Derivation k L L) (h : ∀ x ∈ A, D x ∈ A)
    (x : A) : (restrictDerivationToSubalgebra A D h x : L) = D (x : L) := rfl

theorem exists_logDeriv_kummerGenerator (H : IsKummerGradingDatum m n I O) (D : Derivation k L L)
    (hDK : ∀ c : K, ∃ d : K, D (algebraMap K L c) = algebraMap K L d) (i : Fin r) :
    ∃ c : K, D (n i) = algebraMap K L c * n i := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨g, hg⟩ := H.pow_mem_range i
  obtain ⟨d, hd⟩ := hDK g
  have hn := H.ne_zero i
  have hgL : algebraMap K L g ≠ 0 := by rw [← hg]; exact pow_ne_zero _ hn
  have hg0 : g ≠ 0 := fun h => hgL (by rw [h, map_zero])
  have hm0 : (m : L) ≠ 0 := Nat.cast_ne_zero.mpr (by have := H.one_le; omega)
  refine ⟨d / (m * g), ?_⟩
  have h1 := D.leibniz_pow (n i) m
  rw [hg, hd] at h1
  rw [map_div₀, map_mul, map_natCast]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := H.one_le; omega⟩
  rw [h1, ← hg]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem exists_derivation_algebraMap_mul_kummerMonomial (H : IsKummerGradingDatum m n I O) (D : Derivation k L L)
    (hDK : ∀ c : K, ∃ d : K, D (algebraMap K L c) = algebraMap K L d) (c : K) (a : Fin r → ℤ) :
    ∃ c' : K, D (algebraMap K L c * kummerMonomial n a) = algebraMap K L c' * kummerMonomial n a := by
  have hmon : ∀ s : Finset (Fin r), ∃ e : K, D (∏ i ∈ s, n i ^ a i) = algebraMap K L e * ∏ i ∈ s, n i ^ a i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert j s hj ih =>
      obtain ⟨e, he⟩ := ih
      obtain ⟨cj, hcj⟩ := exists_logDeriv_kummerGenerator H D hDK j
      refine ⟨(a j : K) * cj + e, ?_⟩
      have hnj := H.ne_zero j
      rw [Finset.prod_insert hj, D.leibniz, he, D.leibniz_zpow, hcj, zpow_sub_one₀ (H.ne_zero j)]
      simp only [smul_eq_mul, zsmul_eq_mul, map_add, map_mul, map_intCast]
      field_simp
      ring
  obtain ⟨e, he⟩ := hmon Finset.univ
  obtain ⟨d, hd⟩ := hDK c
  refine ⟨d + c * e, ?_⟩
  rw [D.leibniz, hd, kummerMonomial, he, smul_eq_mul, smul_eq_mul, map_add, map_mul]
  ring

end Gr

end Foliation.Curves.LocalToGlobal
