import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.TranscendentalAdjoinChart
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

namespace TranscendentalAdjunction
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem laurentMonomial_mem_intermediateField {ι : Type} [Fintype ι] {u : ι → Ω} (F : IntermediateField k Ω) (hu : ∀ i, u i ∈ F)
    (a : ι → ℤ) : laurentMonomial u a ∈ F :=
  prod_mem fun i _ => zpow_mem (hu i) _

theorem zpow_mem_of_inv_mem {R : Subalgebra k Ω} {e : Ω} (he : e ∈ R) (hi : e⁻¹ ∈ R) (n : ℤ) : e ^ n ∈ R := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem he _
  · rw [zpow_negSucc, ← inv_pow]; exact pow_mem hi _

theorem laurentMonomial_cast {r r' : ℕ} (h : r = r') (x : Fin r' → Ω) (a : Fin r' → ℤ) :
    laurentMonomial (fun i : Fin r => x (Fin.cast h i)) (fun i => a (Fin.cast h i)) = laurentMonomial x a := by
  subst h; rfl

theorem memIdealSpan_laurentMonomial_mul {R : Subalgebra k Ω} {r c : ℕ} {x : Fin r → Ω} (y : Fin c → Ω) (hx : ∀ j, x j ∈ R)
    (hx0 : ∀ j, x j ≠ 0) {e : Ω} (he : e ∈ R) (α : Fin r → ℤ) (hα : ∀ j, 0 < α j) (j0 : Fin r) :
    MemIdealSpan R (Sum.elim x y) (laurentMonomial x α * e) := by
  classical
  have h1 : α = (α - Pi.single j0 1) + Pi.single j0 1 := by simp
  rw [h1, laurentMonomial_add hx0, laurentMonomial_single, mul_comm (laurentMonomial x _), mul_assoc, mul_comm]
  refine MemIdealSpan.mul_left (mul_mem ?_ he) (MemIdealSpan.self (z := Sum.elim x y) (Sum.inl j0))
  refine laurentMonomial_mem hx fun j => ?_
  have := hα j
  rcases eq_or_ne j j0 with rfl | hj
  · simp; omega
  · simp [hj]; omega

end TranscendentalAdjunction
open Desingularization.SemistableReduction.Charts.TranscendentalAdjunction

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem toricChartAdjoin_of_abhyankarInequality [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hA : AbhyankarInequality k Ω w) (hR : ResidueTranscendentalOrHasMinpoly k Ω w) (hE : ChartExtendsAlgebraicResidue k Ω w) (hP : PerronMultiplicative Ω w) :
    ToricChartAdjoin k Ω w := by
  classical
  intro l C U hU htr hS S hSlt
  set u : Option (Fin C.r) → Ω := fun o => Option.elim o U C.x with hu
  have hU0 : U ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  have hu0 : ∀ o, u o ≠ 0 := fun o => by cases o; exacts [hU0, C.monomialCoordinates_ne_zero _]
  set S' : Finset (Option (Fin C.r) → ℤ) := S ∪ Finset.univ.image (fun o => Pi.single o 1) with hS'
  have hS'lt : ∀ a ∈ S', w (laurentMonomial u a) < 1 := by
    intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · exact hSlt a ha
    · obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 ha
      rw [laurentMonomial_single]; cases o; exacts [hU, (C.x_mem _).2]
  obtain ⟨r', c', b, hrc, hVI, hlt, heq1, hpos, hzero, hmon⟩ := hP (Option (Fin C.r)) u hu0 S' hS'lt
  have hK := essFiniteType_sup_adjoin_of_valuation_le_one hw C hU.le
  have huK : ∀ o, u o ∈ (l ⊔ k⟮U⟯ : IntermediateField k Ω) := fun o => by
    cases o
    · exact (le_sup_right : k⟮U⟯ ≤ l ⊔ k⟮U⟯) (mem_adjoin_simple_self k U)
    · exact (le_sup_left : l ≤ l ⊔ k⟮U⟯) (C.mem_field_of_mem_localRing (C.x_mem _).1)
  have hr1 : r' ≤ C.r := by
    have := le_ratRank_of_valIndep hw hA hK (x := fun j => laurentMonomial u (b (.inl j))) (fun j => laurentMonomial_mem_intermediateField _ huK _) hVI
    rwa [← hS.1, ← C.r_eq] at this
  have hr2 : C.r ≤ r' := by
    let E : (Fin C.r → ℤ) →ₗ[ℤ] (Option (Fin C.r) → ℤ) :=
      { toFun := fun a o => Option.elim o 0 a
        map_add' := fun a a' => by funext o; cases o <;> simp
        map_smul' := fun m a => by funext o; cases o <;> simp }
    let f : (Fin C.r → ℤ) →ₗ[ℤ] (Fin r' → ℤ) := LinearMap.pi fun j => (b.coord (.inl j)).comp E
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have hj : ∀ j, b.repr (E a) (.inl j) = 0 := fun j => by
        have := congrFun ha j
        simpa [f] using this
      have hw1 : w (laurentMonomial u (E a)) = 1 := by
        rw [hmon (E a)]
        simp only [laurentMonomial, map_prod, map_zpow₀]
        refine Finset.prod_eq_one fun i _ => ?_
        rcases i with j | j
        · rw [hj j, zpow_zero]
        · rw [show (∏ x, w (u x) ^ (b (.inr j)) x) = w (laurentMonomial u (b (.inr j))) by simp [laurentMonomial, map_prod, map_zpow₀],
            heq1 j, one_zpow]
      have hprod : laurentMonomial u (E a) = laurentMonomial C.x a := by
        simp [laurentMonomial, Fintype.prod_option, E, u]
      rw [hprod] at hw1
      refine C.valIndep.2 a ?_
      simpa [laurentMonomial, map_prod, map_zpow₀] using hw1
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa using this
  have hr : r' = C.r := le_antisymm hr1 hr2
  have hc : c' = 1 := by simp at hrc; omega
  subst hr hc
  set x' : Fin C.r → Ω := fun j => laurentMonomial u (b (.inl j)) with hx'
  set ζ : Ω := laurentMonomial u (b (.inr 0)) with hζ
  have hζ1 : w ζ = 1 := heq1 0
  have hdec : ∀ a, laurentMonomial u a = laurentMonomial x' (fun j => b.repr a (.inl j)) * ζ ^ b.repr a (.inr 0) := by
    intro a
    rw [hmon a, show laurentMonomial (fun j => laurentMonomial u (b j)) (b.repr a) = ∏ i, laurentMonomial u (b i) ^ b.repr a i from rfl,
      Fintype.prod_sum_type, Fin.prod_univ_one]
    rfl
  have hζK : ζ ∈ (l ⊔ k⟮U⟯ : IntermediateField k Ω) := laurentMonomial_mem_intermediateField _ huK _
  obtain ⟨h, hh⟩ := exists_isResidueMinpolyLift hw hA hR C hK hS.2 le_sup_left hζK hζ1.le
  set s : Finset Ω := Finset.univ.image x' with hs
  have hs_coe : (s : Set Ω) = Set.range x' := by simp [s]
  have hgenF : ∀ F : IntermediateField k Ω, ζ ∈ F → (∀ j, x' j ∈ F) → ∀ a, laurentMonomial u a ∈ F := by
    intro F h1 h2 a
    rw [hdec a]
    exact mul_mem (laurentMonomial_mem_intermediateField F h2 _) (zpow_mem h1 _)
  have hK'eq : (l ⊔ k⟮U⟯ : IntermediateField k Ω) = l ⊔ IntermediateField.adjoin k (insert ζ (s : Set Ω)) := by
    apply le_antisymm
    · refine sup_le le_sup_left (IntermediateField.adjoin_simple_le_iff.2 ?_)
      have := hgenF (l ⊔ IntermediateField.adjoin k (insert ζ (s : Set Ω)))
        ((le_sup_right : IntermediateField.adjoin k _ ≤ _) (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)))
        (fun j => (le_sup_right : IntermediateField.adjoin k _ ≤ _) (IntermediateField.subset_adjoin k _
          (Set.mem_insert_of_mem _ (by rw [hs_coe]; exact ⟨j, rfl⟩)))) (Pi.single none 1)
      rwa [laurentMonomial_single] at this
    · refine sup_le le_sup_left (IntermediateField.adjoin_le_iff.2 ?_)
      rintro z (rfl | hz)
      · exact hζK
      · rw [hs_coe] at hz
        obtain ⟨j, rfl⟩ := hz
        exact laurentMonomial_mem_intermediateField _ huK _
  set R' := localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k (insert ζ (s : Set Ω))) with hR'
  have hCR : C.R ≤ R' := le_sup_left.trans (le_localizationAtCenterSubalgebra _)
  have hadjR : ∀ z ∈ insert ζ (s : Set Ω), z ∈ R' := fun z hz =>
    le_localizationAtCenterSubalgebra _ ((le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin hz))
  have hζR : ζ ∈ R' := hadjR _ (Set.mem_insert _ _)
  have hx'R : ∀ j, x' j ∈ R' := fun j => hadjR _ (Set.mem_insert_of_mem _ (by rw [hs_coe]; exact ⟨j, rfl⟩))
  have hζpow : ∀ n : ℤ, ζ ^ n ∈ R' := zpow_mem_of_inv_mem hζR (inv_mem_localizationAtCenterSubalgebra hζR hζ1)
  have hx'0 : ∀ j, x' j ≠ 0 := hVI.1
  have hmemS' : ∀ a, (a ∈ S ∨ ∃ o, a = Pi.single o 1) → a ∈ S' := by
    rintro a (ha | ⟨o, rfl⟩)
    · exact Finset.mem_union_left _ ha
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨o, Finset.mem_univ _, rfl⟩)
  have hsingR : ∀ o, MemIdealSpan R' (Sum.elim x' (Fin.snoc (α := fun _ => Ω) C.y (h.eval ζ))) (u o) := by
    intro o
    have hp := hpos _ (hmemS' _ (Or.inr ⟨o, rfl⟩))
    have hr0 : 0 < C.r := by
      rcases o with _ | i
      · by_contra h0
        have h0 : C.r = 0 := by omega
        have : w (laurentMonomial u (Pi.single none 1)) = 1 := by
          rw [hdec]
          have : laurentMonomial x' (fun j => b.repr (Pi.single none 1) (.inl j)) = 1 := by
            simp only [laurentMonomial]; exact Finset.prod_eq_one fun j _ => absurd j.2 (by omega)
          rw [this, one_mul, map_zpow₀, hζ1, one_zpow]
        rw [laurentMonomial_single] at this
        exact absurd hU (by simp [u] at this; rw [this]; exact lt_irrefl 1)
      · exact Nat.pos_of_ne_zero fun h0 => absurd i.2 (by omega)
    have := memIdealSpan_laurentMonomial_mul (Fin.snoc (α := fun _ => Ω) C.y (h.eval ζ)) hx'R hx'0 (hζpow (b.repr (Pi.single o 1) (.inr 0))) _ hp ⟨0, hr0⟩
    rwa [← hdec, laurentMonomial_single] at this
  set y' := Fin.snoc (α := fun _ => Ω) C.y (h.eval ζ) with hy'
  have hhR : h.eval ζ ∈ R' := polynomial_eval_mem_of_coeff_mem (fun i => hCR (hh.2.1 i)) hζR
  obtain ⟨C', hC'R, hC'xy⟩ := hE l (l ⊔ k⟮U⟯) C s ζ h C.r (C.c + 1) x' y' R' hK'eq rfl hζ1.le
    (fun a ha => by
      rw [hs] at ha; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha; exact (hlt j).le)
    (fun i => ⟨hx'R i, hlt i⟩)
    (fun j => by
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [y'] using ⟨hhR, hh.2.2.1⟩
      · simpa [y'] using ⟨hCR (C.y_mem j).1, (C.y_mem j).2⟩)
    (fun a ha => by
      rw [hs] at ha; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      exact MemIdealSpan.self (z := Sum.elim x' y') (Sum.inl j))
    (fun i => by
      rcases i with i | j
      · simpa [u, MonomialChart.params] using hsingR (some i)
      · have := MemIdealSpan.self (R := R') (z := Sum.elim x' y') (Sum.inr j.castSucc)
        simpa [y', MonomialChart.params] using this)
    hh
    (by have := MemIdealSpan.self (R := R') (z := Sum.elim x' y') (Sum.inr (Fin.last _))
        simpa [y'] using this)
    hVI (C.r_eq.trans hS.1) (C.s_eq.trans hS.2)
    (by rw [trdeg_sup_adjoin_of_transcendental htr, ← C.dim_eq]; push_cast; ring)
  have hC'x : C'.x = fun i => x' (Fin.cast hC'xy.1 i) := funext fun i => hC'xy.2.2.1 i
  have hmonC' : ∀ a, laurentMonomial u a =
      laurentMonomial C'.x (fun i => b.repr a (.inl (Fin.cast hC'xy.1 i))) * ζ ^ b.repr a (.inr 0) := by
    intro a; rw [hdec a, hC'x, laurentMonomial_cast hC'xy.1 x' (fun j => b.repr a (.inl j))]
  have hmono : ∀ a, C'.IsMonomial (laurentMonomial u a) := fun a =>
    ⟨ζ ^ b.repr a (.inr 0), by rw [hC'R]; exact hζpow _, by rw [map_zpow₀, hζ1, one_zpow], _,
      by rw [hmonC' a, mul_comm]; rfl⟩
  have hy'R : ∀ j, y' j ∈ R' := fun j => by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [y'] using hhR
    · simpa [y'] using hCR (C.y_mem j).1
  have hUR : U ∈ R' := (hsingR none).mem fun i => by rcases i with j | j; exacts [hx'R j, hy'R j]
  refine ⟨C', ζ, h, b (.inr 0), rfl, hζ1, hh, fun i => ⟨b (.inl (Fin.cast hC'xy.1 i)), by rw [hC'x]⟩,
    ⟨rfl, hC'xy.2.1, fun i => rfl, hC'xy.2.2.2⟩, ?_,
    fun a => ⟨_, _, hmonC' a, fun ha j => hpos a (hmemS' a ha) _⟩, fun A hA' => ?_⟩
  · rw [hC'R, hC'xy.range_monomialCoordinates_and_parameters.1, ← hs_coe]
  · refine C'.hasMonomialDenominatorsOver_of_localRing_eq (B := C.R ⊔ Algebra.adjoin k (insert ζ (s : Set Ω))) hC'R ?_ ?_
    · rw [hC'R]; exact sup_le (hA'.1.trans hCR) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hUR))
    · obtain ⟨D, hAD, hD⟩ := C'.exists_subalgebra_hasMonomialDenominator_iff (A ⊔ Algebra.adjoin k {U})
      have humono : ∀ o, C'.IsMonomial (u o) := fun o => by
        have := hmono (Pi.single o 1); rwa [laurentMonomial_single] at this
      have hCD : ∀ f ∈ C.R, f ∈ D := fun f hf => (hD f).2
        (MonomialChart.HasMonomialDenominator.of_localRing_le (C := C) (hC'R ▸ hCR) (fun i => humono (some i)) le_sup_left (hA'.2 f hf))
      have huD : ∀ o, u o ∈ D := fun o => by
        cases o
        · exact hAD ((le_sup_right : Algebra.adjoin k {U} ≤ _) (Algebra.subset_adjoin rfl))
        · exact hCD _ (C.x_mem _).1
      have hzp : ∀ o (n : ℤ), u o ^ n ∈ D := by
        intro o n
        rcases n with n | n
        · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem (huD o) _
        · rw [zpow_negSucc, inv_eq_one_div]
          exact (hD _).2 (MonomialChart.HasMonomialDenominator.div (MonomialChart.HasMonomialDenominator.of_mem (one_mem _))
            ((hD _).1 (pow_mem (huD o) _)) ((humono o).pow _))
      have hmonD : ∀ a, laurentMonomial u a ∈ D := fun a => prod_mem fun o _ => hzp o (a o)
      have hle : C.R ⊔ Algebra.adjoin k (insert ζ (s : Set Ω)) ≤ D := by
        refine sup_le hCD (Algebra.adjoin_le ?_)
        rintro z (rfl | hz)
        · exact hmonD _
        · rw [hs_coe] at hz; obtain ⟨j, rfl⟩ := hz; exact hmonD _
      exact fun g hg => (hD g).1 (hle hg)

end Desingularization.SemistableReduction.Charts
