import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.TorusCoactionPredicates
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

namespace TorusCoaction

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K j)

lemma mul_mem_iSup {x y : K} (hx : x ∈ ⨆ l, G.pc l) (hy : y ∈ ⨆ l, G.pc l) :
    x * y ∈ ⨆ l, G.pc l := by
  refine Submodule.iSup_induction G.pc (motive := fun x => x * y ∈ ⨆ l, G.pc l) hx ?_ (by simp)
    (fun x x' h h' => by rw [add_mul]; exact add_mem h h')
  intro l x hx'
  refine Submodule.iSup_induction G.pc (motive := fun y => x * y ∈ ⨆ l, G.pc l) hy ?_ (by simp)
    (fun y y' h h' => by rw [mul_add]; exact add_mem h h')
  intro m y hy'
  exact Submodule.mem_iSup_of_mem (l + m) (G.mul l m x y hx' hy')

def homogeneousSpan : Subalgebra k K :=
  (⨆ l, G.pc l).toSubalgebra (Submodule.mem_iSup_of_mem 0 G.one) (fun _ _ hx hy => mul_mem_iSup G hx hy)

lemma mem_iff_mem_iSup_graded {x : K} : x ∈ homogeneousSpan G ↔ x ∈ ⨆ l, G.pc l := by simp [homogeneousSpan]

lemma mem_of_mem_graded (l) {x : K} (hx : x ∈ G.pc l) : x ∈ homogeneousSpan G := (mem_iff_mem_iSup_graded G).2 (Submodule.mem_iSup_of_mem l hx)

noncomputable def sumOfPieces : (Π₀ l, G.pc l) →ₗ[k] K := DFinsupp.lsum ℕ (fun l => (G.pc l).subtype)

lemma directSumMap_injective : Function.Injective (sumOfPieces G) := G.indep.dfinsupp_lsum_injective

lemma directSumMap_surjective (f : homogeneousSpan G) : ∃ d, sumOfPieces G d = f :=
  (Submodule.mem_iSup_iff_exists_dfinsupp _ _).1 ((mem_iff_mem_iSup_graded G).1 f.2)

variable {O : Type u} [CommRing O] (φ : K →+* O) (χ : (Fin j → ℤ) → O)

noncomputable def twistOnPiece (l : Fin j → ℤ) : G.pc l →+ O where
  toFun x := φ x * χ l
  map_zero' := by simp
  map_add' x y := by simp [add_mul]

noncomputable def twistOnFamilies : (Π₀ l, G.pc l) →+ O := DFinsupp.sumAddHom (twistOnPiece G φ χ)

noncomputable def twist (f : homogeneousSpan G) : O := twistOnFamilies G φ χ (Classical.choose (directSumMap_surjective G f))

variable {G}

lemma twist_eq_of_sum_eq (f : homogeneousSpan G) (d : Π₀ l, G.pc l) (hd : sumOfPieces G d = f) : twist G φ χ f = twistOnFamilies G φ χ d := by
  unfold twist
  rw [directSumMap_injective G ((Classical.choose_spec (directSumMap_surjective G f)).trans hd.symm)]

lemma twist_add (f f' : homogeneousSpan G) : twist G φ χ (f + f') = twist G φ χ f + twist G φ χ f' := by
  obtain ⟨d, hd⟩ := directSumMap_surjective G f
  obtain ⟨d', hd'⟩ := directSumMap_surjective G f'
  rw [twist_eq_of_sum_eq φ χ f d hd, twist_eq_of_sum_eq φ χ f' d' hd', twist_eq_of_sum_eq φ χ (f + f') (d + d')
    (by rw [map_add, hd, hd']; rfl), map_add]

lemma twist_zero : twist G φ χ 0 = 0 := by
  rw [twist_eq_of_sum_eq φ χ 0 0 (by rw [map_zero]; rfl), map_zero]

lemma twist_apply_of_mem_graded (w : Fin j → ℤ) (f : homogeneousSpan G) (hf : (f : K) ∈ G.pc w) : twist G φ χ f = φ f * χ w := by
  rw [twist_eq_of_sum_eq φ χ f (DFinsupp.single w ⟨f, hf⟩) (by simp [sumOfPieces])]
  simp [twistOnFamilies, twistOnPiece]

lemma induction_on_homogeneous (P : homogeneousSpan G → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hh : ∀ l (a : homogeneousSpan G), (a : K) ∈ G.pc l → P a) (a : homogeneousSpan G) : P a := by
  have key : ∀ (x : K) (hx : x ∈ ⨆ l, G.pc l), P ⟨x, (mem_iff_mem_iSup_graded G).2 hx⟩ := by
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem l x hx => exact hh l _ hx
    | zero => exact h0
    | add x y hx hy ihx ihy => exact hadd _ _ ihx ihy
  exact key a ((mem_iff_mem_iSup_graded G).1 a.2)

lemma twist_mul (hχ : ∀ u v, χ (u + v) = χ u * χ v) (a b : homogeneousSpan G) :
    twist G φ χ (a * b) = twist G φ χ a * twist G φ χ b := by
  induction a using induction_on_homogeneous generalizing b with
  | h0 => simp [twist_zero]
  | hadd a a' ha ha' => rw [add_mul, twist_add, twist_add, ha, ha', add_mul]
  | hh l a hal =>
    induction b using induction_on_homogeneous with
    | h0 => simp [twist_zero]
    | hadd b b' hb hb' => rw [mul_add, twist_add, twist_add, hb, hb', mul_add]
    | hh m b hbm =>
      rw [twist_apply_of_mem_graded φ χ l a hal, twist_apply_of_mem_graded φ χ m b hbm,
        twist_apply_of_mem_graded φ χ (l + m) (a * b) (G.mul l m a b hal hbm), MulMemClass.coe_mul, map_mul, hχ]
      ring

noncomputable def twistRingHom (h0 : χ 0 = 1) (hχ : ∀ u v, χ (u + v) = χ u * χ v) : homogeneousSpan G →+* O where
  toFun := twist G φ χ
  map_one' := by rw [twist_apply_of_mem_graded φ χ 0 1 G.one]; simp [h0]
  map_mul' := twist_mul φ χ hχ
  map_zero' := twist_zero φ χ
  map_add' := twist_add φ χ

lemma twistRingHom_apply_of_mem_graded (h0 : χ 0 = 1) (hχ : ∀ u v, χ (u + v) = χ u * χ v) (w : Fin j → ℤ) (f : homogeneousSpan G)
    (hf : (f : K) ∈ G.pc w) : twistRingHom φ χ h0 hχ f = φ f * χ w := twist_apply_of_mem_graded φ χ w f hf

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {l r : ℕ}

noncomputable def torusVar (m : Fin r) : FractionRing (MvPolynomial (Fin r) K) :=
  algebraMap (MvPolynomial (Fin r) K) _ (MvPolynomial.X m)

lemma algebraMap_X_ne_zero (m : Fin r) : torusVar (K := K) m ≠ 0 := by
  unfold torusVar
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact MvPolynomial.X_ne_zero m

noncomputable def torusCharacter (w : Fin (l + r) → ℤ) : FractionRing (MvPolynomial (Fin r) K) :=
  ∏ m, torusVar m ^ (w (Fin.natAdd l m))

lemma torusCharacter_zero : torusCharacter (K := K) (l := l) (r := r) 0 = 1 := by simp [torusCharacter]

lemma torusCharacter_add (u v : Fin (l + r) → ℤ) : torusCharacter (K := K) (u + v) = torusCharacter u * torusCharacter v := by
  simp only [torusCharacter, Pi.add_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun m _ => zpow_add₀ (algebraMap_X_ne_zero m) _ _

variable (G : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K (l + r))

noncomputable def coactionOnHomogeneousSpan : homogeneousSpan G →+* FractionRing (MvPolynomial (Fin r) K) :=
  twistRingHom (algebraMap K _) (torusCharacter (l := l)) torusCharacter_zero torusCharacter_add

omit [CommRing k] [Algebra k K] in
lemma algebraMap_C (f : K) : algebraMap (MvPolynomial (Fin r) K) (FractionRing (MvPolynomial (Fin r) K))
    (MvPolynomial.C f) = algebraMap K _ f := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin r) K), MvPolynomial.algebraMap_eq]

omit [CommRing k] [Algebra k K] in
lemma algebraMap_X_zpow_mul_pow (m : Fin r) (a : ℤ) (N : ℕ) (h : 0 ≤ a + N) :
    torusVar (K := K) m ^ a * torusVar m ^ N = algebraMap (MvPolynomial (Fin r) K) (FractionRing (MvPolynomial (Fin r) K))
      (MvPolynomial.X m ^ (a + N).toNat) := by
  rw [map_pow]
  change _ = torusVar (K := K) m ^ (a + N).toNat
  rw [← zpow_natCast (torusVar m) (a + N).toNat, Int.toNat_of_nonneg h, zpow_add₀ (algebraMap_X_ne_zero m), zpow_natCast]

noncomputable def prodVars : MvPolynomial (Fin r) K := ∏ m, MvPolynomial.X m

omit [CommRing k] [Algebra k K] in
lemma algebraMap_prod_X : algebraMap _ (FractionRing (MvPolynomial (Fin r) K)) (prodVars (K := K) (r := r)) = ∏ m, torusVar m := by
  simp [prodVars, torusVar, map_prod]

omit [CommRing k] [Algebra k K] in
lemma eval_one_prod_X : MvPolynomial.eval (fun _ => (1 : K)) (prodVars (r := r)) = 1 := by simp [prodVars]

lemma exists_mul_prod_pow_eq_algebraMap (b : homogeneousSpan G) : ∃ N : ℕ, ∃ P : MvPolynomial (Fin r) K,
    coactionOnHomogeneousSpan G b * (∏ m, torusVar m) ^ N = algebraMap _ _ P ∧ MvPolynomial.eval (fun _ => (1 : K)) P = b := by
  induction b using induction_on_homogeneous with
  | h0 => exact ⟨0, 0, by simp, by simp⟩
  | hadd a b ha hb =>
    obtain ⟨Na, Pa, ha1, ha2⟩ := ha
    obtain ⟨Nb, Pb, hb1, hb2⟩ := hb
    refine ⟨Na + Nb, Pa * prodVars ^ Nb + Pb * prodVars ^ Na, ?_, ?_⟩
    · rw [map_add (coactionOnHomogeneousSpan G), map_add (algebraMap _ _), map_mul, map_mul, map_pow, map_pow, algebraMap_prod_X, ← ha1, ← hb1,
        pow_add]
      ring
    · simp [ha2, hb2, eval_one_prod_X]
  | hh w f hf =>
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ m, 0 ≤ w (Fin.natAdd l m) + N := by
      refine ⟨∑ n, (w (Fin.natAdd l n)).natAbs, fun m => ?_⟩
      have h1 : (w (Fin.natAdd l m)).natAbs ≤ ∑ n, (w (Fin.natAdd l n)).natAbs :=
        Finset.single_le_sum (f := fun n => (w (Fin.natAdd l n)).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ m)
      have h2 : -(w (Fin.natAdd l m)) ≤ ((w (Fin.natAdd l m)).natAbs : ℤ) := by
        rw [← Int.natAbs_neg]; exact Int.le_natAbs
      have h3 : ((w (Fin.natAdd l m)).natAbs : ℤ) ≤ ((∑ n, (w (Fin.natAdd l n)).natAbs : ℕ) : ℤ) := by
        exact_mod_cast h1
      linarith
    refine ⟨N, MvPolynomial.C (f : K) * ∏ m, MvPolynomial.X m ^ (w (Fin.natAdd l m) + N).toNat, ?_, ?_⟩
    · unfold coactionOnHomogeneousSpan
      rw [twistRingHom_apply_of_mem_graded _ _ _ _ w f hf, map_mul, algebraMap_C, map_prod, mul_assoc]
      congr 1
      unfold torusCharacter
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun m _ => algebraMap_X_zpow_mul_pow m _ N (hN m)
    · simp

lemma coaction_injective : Function.Injective (coactionOnHomogeneousSpan G) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨N, P, h1, h2⟩ := exists_mul_prod_pow_eq_algebraMap G b
  rw [hb, zero_mul, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h1
  rw [h1, map_zero] at h2
  exact Subtype.ext (h2.symm.trans (ZeroMemClass.coe_zero _).symm)

lemma isFractionRing : IsFractionRing (homogeneousSpan G) K := by
  have : FaithfulSMul (homogeneousSpan G) K := (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine IsFractionRing.of_field (R := homogeneousSpan G) (K := K) fun z => ?_
  obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac z
  exact ⟨⟨a, (mem_iff_mem_iSup_graded G).2 ha⟩, ⟨b, (mem_iff_mem_iSup_graded G).2 hb⟩, rfl⟩

end

end TorusCoaction

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TorusCoaction in
theorem existsTorusCoaction : ExistsTorusCoaction.{u} := by
  intro k K _ _ _ l r G
  have := isFractionRing G
  let c0 : K →+* FractionRing (MvPolynomial (Fin r) K) := IsFractionRing.lift (coaction_injective G)
  have hc : ∀ (w : Fin (l + r) → ℤ) (f : K), f ∈ G.pc w → c0 f = algebraMap K _ f *
      ∏ m, (algebraMap (MvPolynomial (Fin r) K) _ (MvPolynomial.X m)) ^ (w (Fin.natAdd l m)) := by
    intro w f hf
    have h1 := IsFractionRing.lift_algebraMap (K := K) (coaction_injective G) ⟨f, mem_of_mem_graded G w hf⟩
    refine h1.trans ?_
    exact twistRingHom_apply_of_mem_graded _ _ _ _ w ⟨f, mem_of_mem_graded G w hf⟩ hf
  refine ⟨{ c0 with commutes' := fun a => ?_ }, hc⟩
  have ha : algebraMap k K a ∈ G.pc 0 := by
    rw [Algebra.algebraMap_eq_smul_one]; exact (G.pc 0).smul_mem a G.one
  change c0 (algebraMap k K a) = _
  rw [hc 0 _ ha, IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r) K) (FractionRing _),
    MvPolynomial.algebraMap_apply, algebraMap_C]
  simp

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
