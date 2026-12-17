import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelStratumIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdealPrime
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.LevelModels.RationalCones.EtaleReduced
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.MonomialTerm
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.StratumDescent
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DiscreteLevelProperties
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelSubrings Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K]

theorem isUnitIn_mul_of_isUnitIn {R : Subalgebra vk.integer K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem le_of_localizationAt_le {A : Subalgebra vk.integer K} {q p₁ : Ideal A} (hq : q.IsPrime)
    (hle : localizationAt A p₁ ≤ localizationAt A q) : q ≤ p₁ := by
  intro x hx
  by_contra hn
  have hx0 : (x : K) ≠ 0 := fun h => hn (by
    have : x = 0 := Subtype.ext h
    rw [this]; exact p₁.zero_mem)
  exact not_isUnitIn_localizationAt_of_mem A q hq x hx ⟨le_localizationAt A q x.2, hx0, hle (Algebra.subset_adjoin (Set.mem_union_right _ ⟨x, hn, rfl⟩))⟩

noncomputable def nonunitMonomialIdeal (π : IdealSheaf vk K) (S : Subalgebra vk.integer K) : Ideal S :=
  Ideal.span {y : S | (y : K) ∈ monomials π S ∧ ¬ IsUnitIn S (y : K)}

def nonunitMonomialIdealSet (π : IdealSheaf vk K) (S : Subalgebra vk.integer K) : Set K := {x | ∃ h : x ∈ S, (⟨x, h⟩ : S) ∈ nonunitMonomialIdeal π S}

theorem nonunitMonomialIdealSet_mul_mem (π : IdealSheaf vk K) (S : Subalgebra vk.integer K) {r x : K} (hr : r ∈ S) (hx : x ∈ nonunitMonomialIdealSet π S) : (r * x) ∈ nonunitMonomialIdealSet π S := by
  obtain ⟨h, hm⟩ := hx
  exact ⟨S.mul_mem hr h, (nonunitMonomialIdeal π S).mul_mem_left (⟨r, hr⟩ : S) hm⟩

theorem nonunitMonomialIdealSet_add_mem (π : IdealSheaf vk K) (S : Subalgebra vk.integer K) {x y : K} (hx : x ∈ nonunitMonomialIdealSet π S) (hy : y ∈ nonunitMonomialIdealSet π S) : (x + y) ∈ nonunitMonomialIdealSet π S := by
  obtain ⟨h, hm⟩ := hx
  obtain ⟨h', hm'⟩ := hy
  exact ⟨S.add_mem h h', (nonunitMonomialIdeal π S).add_mem hm hm'⟩

theorem zero_mem_nonunitMonomialIdealSet (π : IdealSheaf vk K) (S : Subalgebra vk.integer K) : 0 ∈ nonunitMonomialIdealSet π S := ⟨S.zero_mem, (nonunitMonomialIdeal π S).zero_mem⟩

def unitFace {r m : ℕ} (t : Fin m → Fin r → kˣ) : Set (k × (Fin r → ℤ)) := {q | q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t ∧ q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t}

theorem one_mem_face {r m : ℕ} (t : Fin m → Fin r → kˣ) : ((1 : k), (0 : Fin r → ℤ)) ∈ unitFace (vk := vk) t := by
  have h : ((1 : k), (0 : Fin r → ℤ)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t := fun s => by simp
  exact ⟨h, one_ne_zero, by simpa using h⟩

theorem mul_mem_face {r m : ℕ} (t : Fin m → Fin r → kˣ) : ∀ a ∈ unitFace (vk := vk) t, ∀ b ∈ unitFace (vk := vk) t, (a.1 * b.1, a.2 + b.2) ∈ unitFace (vk := vk) t := by
  rintro a ⟨ha, ha0, hai⟩ b ⟨hb, hb0, hbi⟩
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid ha hb, mul_ne_zero ha0 hb0, ?_⟩
  have h := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid hai hbi
  have e : ((a.1 * b.1)⁻¹, -(a.2 + b.2)) = ((a.1⁻¹ * b.1⁻¹, -a.2 + -b.2) : k × (Fin r → ℤ)) := by
    rw [mul_inv, neg_add]
  show ((a.1 * b.1)⁻¹, -(a.2 + b.2)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t
  rw [e]; exact h

theorem mem_face_of_mul_mem {r m : ℕ} (t : Fin m → Fin r → kˣ) : ∀ a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t, ∀ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t, (a.1 * b.1, a.2 + b.2) ∈ unitFace (vk := vk) t → a ∈ unitFace (vk := vk) t := by
  rintro a ha b hb ⟨-, h0, hi⟩
  have ha0 : a.1 ≠ 0 := left_ne_zero_of_mul h0
  have hb0 : b.1 ≠ 0 := right_ne_zero_of_mul h0
  refine ⟨ha, ha0, ?_⟩
  have h := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid hb hi
  have e : ((a.1⁻¹, -a.2) : k × (Fin r → ℤ)) = (b.1 * (a.1 * b.1)⁻¹, b.2 + -(a.2 + b.2)) := by
    refine Prod.ext ?_ ?_
    · show a.1⁻¹ = b.1 * (a.1 * b.1)⁻¹
      field_simp
    · show -a.2 = b.2 + -(a.2 + b.2)
      abel
  rw [e]; exact h

theorem nonunitMonomialIdeal_isPrime [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : SpecLocalizationProperties vk) (hGC : LogChartNearGoodPoint vk) (hMonomialEqUnitMulTerm : MonomialEqUnitMulTerm vk) (hTermMemMonomialsNonUnit : TermMemMonomialsAndNonUnitIff vk) (hFP : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.FaceRadicalPrime vk) (hCF : FaceIdealPrime vk)
    (π : IdealSheaf vk K) (hgen : ∀ A : Subalgebra vk.integer K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → ∃ G : Set K, G.Finite ∧ IsGeneratedOn A π G)
    (S : Subalgebra vk.integer K) (hpt : IsPoint S) (hπS : π S ⊆ S) (C' : LogCoordinates S (π S)) : (nonunitMonomialIdeal π S).IsPrime := by
  classical
  set F := unitFace (vk := vk) C'.t with hFdef
  have hFQ : F ⊆ C'.monoid := fun q hq => hq.1
  have hpt' := hpt
  obtain ⟨A₀, hA₀, hRA₀⟩ := hpt
  obtain ⟨s, hsA, hsU, a₀, hLC⟩ := hGC K π A₀ S hA₀ hRA₀ (hgen A₀ hA₀) C'
  have hA := hB.away_chart hA₀ hsA hsU.2.1
  have hRA : S ∈ spec (away A₀ s) := by rw [hA.2]; exact ⟨hRA₀, hsU⟩
  set A := away A₀ s with hAdef
  obtain ⟨-, hOM, ⟨hPA, hE⟩, hind, -⟩ := hLC
  clear_value A
  obtain ⟨q₀, hq₀, hRq⟩ := hRA
  have hAR : (A : Set K) ⊆ S := by
    intro x hx; rw [hRq]; exact Algebra.subset_adjoin (Set.mem_union_left _ hx)
  have hinvR : ∀ t : A, t ∉ q₀ → ((t : K))⁻¹ ∈ S := by
    intro t ht; rw [hRq]; exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨t, ht, rfl⟩)
  have hfrac : ∀ x ∈ S, ∃ a t : A, t ∉ q₀ ∧ x = (a : K) / t := by
    intro x hx; rw [hRq] at hx; exact exists_eq_div_of_mem_localizationAt_of_isPrime A q₀ hq₀ hx
  have hne : ∀ t : A, t ∉ q₀ → (t : K) ≠ 0 := fun t ht h => ht (by
    have : t = 0 := Subtype.ext h
    rw [this]; exact q₀.zero_mem)
  have hq₀mul : ∀ t t' : A, t ∉ q₀ → t' ∉ q₀ → t * t' ∉ q₀ := fun t t' ht ht' h =>
    (hq₀.mem_or_mem h).elim ht ht'
  set P₀ := monoidTermAlgebra (vk := vk) C'.e C'.monoid C'.y C'.W with hP₀def
  obtain ⟨pF, hpF, hmem, hspan⟩ := hCF K _ _ _ C'.e C'.monoid F C'.y C'.W hOM hind hFQ (one_mem_face C'.t) (fun q hq => hq.2.1)
    (mul_mem_face C'.t) (mem_face_of_mul_mem C'.t)
  have hPA' : P₀ ≤ A := hPA
  let _ : Algebra P₀ A := (Subalgebra.inclusion hPA').toRingHom.toAlgebra
  have : Algebra.Etale P₀ A := hE
  have htP : ∀ q ∈ C'.monoid, monomialTerm C'.e q ∈ P₀ := fun q hq => Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))
  set I := pF.map (algebraMap P₀ A) with hIdef
  have hIrad : I.IsRadical := EtaleReduced.map_isRadical_of_etale pF
  have hmonoP : ∀ q ∈ C'.monoid, q ∉ F → monomialTerm C'.e q ∈ nonunitMonomialIdealSet π S := by
    intro q hq hqF
    by_cases hq0 : q.1 = 0
    · have : monomialTerm C'.e q = 0 := by simp [monomialTerm, hq0]
      rw [this]; exact zero_mem_nonunitMonomialIdealSet π S
    · obtain ⟨hM, hN⟩ := hTermMemMonomialsNonUnit K π S hpt' hπS C' q hq hq0
      exact ⟨hM.1, Ideal.subset_span ⟨hM, (hN.2 fun hi => hqF ⟨hq, hq0, hi⟩).2⟩⟩
  have hform : ∀ m : S, (m : K) ∈ monomials π S → ¬ IsUnitIn S (m : K) → ∃ q ∈ C'.monoid, q.1 ≠ 0 ∧ q ∉ F ∧ IsUnitIn S ((m : K) / monomialTerm C'.e q) := by
    intro m hmM hmU
    obtain ⟨q, hq, hq0, hu⟩ := hMonomialEqUnitMulTerm K π S hpt' C' m hmM
    refine ⟨q, hq, hq0, fun hqF => hmU ?_, hu⟩
    obtain ⟨hM, hN⟩ := hTermMemMonomialsNonUnit K π S hpt' hπS C' q hq hq0
    have hU : IsUnitIn S (monomialTerm C'.e q) := by
      by_contra hn
      exact hN.1 ⟨hM.1, hn⟩ hqF.2.2
    have e : (m : K) = (m : K) / monomialTerm C'.e q * monomialTerm C'.e q := by
      rw [div_mul_cancel₀ _ hU.2.1]
    rw [e]; exact _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.isUnitIn_mul_of_isUnitIn hu hU
  have K1 : ∀ z : A, z ∈ I → (z : K) ∈ nonunitMonomialIdealSet π S := by
    intro z hz
    have hz' : z ∈ Ideal.span ((algebraMap P₀ A) '' (pF : Set P₀)) := hz
    clear hz
    induction hz' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      show (w : K) ∈ nonunitMonomialIdealSet π S
      have hw' := hspan hw
      clear hw
      induction hw' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, haF, hxa⟩ := hx
        rw [hxa]; exact hmonoP a ha haF
      | zero => exact zero_mem_nonunitMonomialIdealSet π S
      | add x y _ _ hx hy => exact nonunitMonomialIdealSet_add_mem π S hx hy
      | smul c x _ hx => exact nonunitMonomialIdealSet_mul_mem π S (hAR (hPA' c.2)) hx
    | zero => exact zero_mem_nonunitMonomialIdealSet π S
    | add x y _ _ hx hy => exact nonunitMonomialIdealSet_add_mem π S hx hy
    | smul c x _ hx => exact nonunitMonomialIdealSet_mul_mem π S (hAR c.2) hx
  have K2 : ∀ m : S, m ∈ nonunitMonomialIdeal π S → ∃ t : A, t ∉ q₀ ∧ ∃ w : A, w ∈ I ∧ (w : K) = m * t := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨hmM, hmU⟩ := hm
      obtain ⟨a, ha, ha0, haF, hu⟩ := hform m hmM hmU
      obtain ⟨b, t, ht, hbt⟩ := hfrac _ hu.1
      have hmono0 : monomialTerm C'.e a ≠ 0 := mul_ne_zero ((map_ne_zero _).2 ha0) (Units.ne_zero _)
      refine ⟨t, ht, b * algebraMap P₀ A ⟨monomialTerm C'.e a, htP a ha⟩,
        Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ((hmem _ a ha rfl).2 haF)), ?_⟩
      have ht0 := hne t ht
      have e2 : (b : K) = (m : K) / monomialTerm C'.e a * t := by rw [hbt]; field_simp
      show (b : K) * monomialTerm C'.e a = m * t
      rw [e2]; field_simp
    | zero => exact ⟨1, (Ideal.ne_top_iff_one _).1 hq₀.ne_top, 0, I.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨t₁, ht₁, w₁, hw₁, e₁⟩ := hx
      obtain ⟨t₂, ht₂, w₂, hw₂, e₂⟩ := hy
      refine ⟨t₁ * t₂, hq₀mul _ _ ht₁ ht₂, w₁ * t₂ + w₂ * t₁,
        I.add_mem (I.mul_mem_right _ hw₁) (I.mul_mem_right _ hw₂), ?_⟩
      push_cast; rw [e₁, e₂]; ring
    | smul r x _ hx =>
      obtain ⟨t, ht, w, hw, e⟩ := hx
      obtain ⟨c, t', ht', hct⟩ := hfrac _ r.2
      refine ⟨t * t', hq₀mul _ _ ht ht', c * w, I.mul_mem_left _ hw, ?_⟩
      have ht0 := hne t' ht'
      show (c : K) * w = (r : K) * x * (t * t')
      rw [e, hct]; field_simp
  have hRad : ∀ x : S, ∀ n : ℕ, x ^ n ∈ nonunitMonomialIdeal π S → x ∈ nonunitMonomialIdeal π S := by
    intro x n hxn
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero] at hxn
      rw [(Ideal.eq_top_iff_one _).2 hxn]; exact Submodule.mem_top
    obtain ⟨t, ht, w, hw, hwe⟩ := K2 _ hxn
    obtain ⟨a, s', hs', hx⟩ := hfrac _ x.2
    have hs0 := hne s' hs'
    have hat : (a * t) ^ n ∈ I := by
      have e : (a * t) ^ n = w * s' ^ n * t ^ (n - 1) := by
        apply Subtype.ext
        push_cast
        rw [hwe]
        have hxa : (a : K) = (x : K) * s' := by rw [hx]; field_simp
        rw [hxa]
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
      rw [e]; exact I.mul_mem_right _ (I.mul_mem_right _ hw)
    have hat' : a * t ∈ I := hIrad ⟨n, hat⟩
    obtain ⟨h1, h2⟩ := nonunitMonomialIdealSet_mul_mem π S (hinvR _ (hq₀mul _ _ hs' ht)) (K1 _ hat')
    have e : ((s' * t : A) : K)⁻¹ * ((a * t : A) : K) = x := by
      have := hne t ht
      push_cast; rw [hx]; field_simp
    have : (⟨_, h1⟩ : S) = x := Subtype.ext e
    rw [← this]; exact h2
  obtain ⟨η₀, hη₀, hchar⟩ := hFP K π S hpt' C' F hFQ (one_mem_face C'.t) (mul_mem_face C'.t) (mem_face_of_mul_mem C'.t)
  obtain ⟨q, hq, rfl⟩ := hη₀
  have hle1 : nonunitMonomialIdeal π S ≤ q := by
    refine Ideal.span_le.2 ?_
    rintro m ⟨hmM, hmU⟩
    obtain ⟨a, ha, ha0, haF, hu⟩ := hform m hmM hmU
    have hmono0 : monomialTerm C'.e a ≠ 0 := mul_ne_zero ((map_ne_zero _).2 ha0) (Units.ne_zero _)
    have htS : monomialTerm C'.e a ∈ S := hAR (hPA' (htP a ha))
    have hnU := (hchar _ ⟨q, hq, rfl⟩).2 le_rfl a ha ha0 haF
    have hmq : (⟨monomialTerm C'.e a, htS⟩ : S) ∈ q := by
      by_contra hn
      exact hnU ⟨le_localizationAt _ _ htS, hmono0, Algebra.subset_adjoin (Set.mem_union_right _ ⟨_, hn, rfl⟩)⟩
    have e : m = (⟨(m : K) / monomialTerm C'.e a, hu.1⟩ : S) * ⟨monomialTerm C'.e a, htS⟩ := by
      apply Subtype.ext; push_cast; field_simp
    rw [SetLike.mem_coe, e]; exact q.mul_mem_left _ hmq
  have hle2 : q ≤ nonunitMonomialIdeal π S := by
    intro x hx
    by_contra hxP
    have hdisj : Disjoint ((nonunitMonomialIdeal π S : Set S)) (Submonoid.powers x) := by
      rw [Set.disjoint_left]
      rintro y hy ⟨n, rfl⟩
      exact hxP (hRad x n hy)
    obtain ⟨p₁, hp₁, hPp₁, hdisj₁⟩ := Ideal.exists_le_prime_disjoint _ _ hdisj
    have hcond : ∀ a ∈ C'.monoid, a.1 ≠ 0 → a ∉ F → ¬ IsUnitIn (localizationAt S p₁) (monomialTerm C'.e a) := by
      intro a ha _ haF
      obtain ⟨h1, h2⟩ := hmonoP a ha haF
      exact not_isUnitIn_localizationAt_of_mem S p₁ hp₁ ⟨_, h1⟩ (hPp₁ h2)
    have hle := (hchar _ ⟨p₁, hp₁, rfl⟩).1 hcond
    have hqp := le_of_localizationAt_le hq hle
    exact Set.disjoint_left.1 hdisj₁ (hqp hx) (Submonoid.mem_powers x)
  rw [le_antisymm hle1 hle2]; exact hq
end
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem levelStratumIdealIsPrime_of_faceRadicalPrime (hCD : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u}) (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (h : LevelPropertiesOfDiscrete g) (L : FunctionFieldForm g K)
    (hFP : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.FaceRadicalPrime L.valuation) (hCF : FaceIdealPrime L.valuation)
    (R : Subalgebra g.vE.integer K) (hF : IsFunctionField g K) (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R) (hGL : HasLogCoordOfLevel L R)
    (hpt : IsPoint (L.restrictSubalgebra R)) : LevelStratumIdealIsPrime L R := by
  obtain ⟨C, he, hy, hW, ht⟩ := hGL
  obtain ⟨C', -⟩ := hCD p kk g K L R hF hV hP C he hy hW ht
  have hp : ∀ A : Subalgebra L.valuation.integer L.FormField, L.uniformizerForm ∈ A := fun A => A.algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer)
  have hO := h.valuedFieldFoundations L.toDiscreteSubfieldOver
  have hΛ := h.inf L.toDiscreteSubfieldOver
  refine nonunitMonomialIdeal_isPrime (ValuedFieldAxioms.specLocalization_properties L.valuation hO hΛ) (ValuedFieldAxioms.logChartNearGoodPoint L.valuation hO hΛ) (ValuedFieldAxioms.monomialEqUnitMulTerm L.valuation hO hΛ)
    (ValuedFieldAxioms.termMemMonomialsAndNonUnitIff L.valuation hO hΛ) hFP hCF L.uniformizerIdeal
    (fun A _ => ⟨{L.uniformizerForm}, Set.finite_singleton _, Set.singleton_subset_iff.2 (hp A), fun _ _ => rfl⟩) (L.restrictSubalgebra R) hpt ?_ C'
  intro x hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [Subalgebra.smul_def]; exact (L.restrictSubalgebra R).mul_mem b.2 (hp _)

end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
