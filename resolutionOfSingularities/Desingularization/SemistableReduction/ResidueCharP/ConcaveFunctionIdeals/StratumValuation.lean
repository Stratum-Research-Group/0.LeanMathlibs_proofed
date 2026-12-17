import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelStratumIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdealPrime
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.LevelModels.RationalCones.EtaleReduced
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.MonomialTerm
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.CommutativeAlgebraAtLevels

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelSubrings Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K]

theorem isUnitIn_mul_of_mem_stratum {R : Subalgebra vk.integer K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem stratum_le_of_localization_le {A : Subalgebra vk.integer K} {q p₁ : Ideal A} (hq : q.IsPrime)
    (hle : localizationAt A p₁ ≤ localizationAt A q) : q ≤ p₁ := by
  intro x hx
  by_contra hn
  have hx0 : (x : K) ≠ 0 := fun h => hn (by
    have : x = 0 := Subtype.ext h
    rw [this]; exact p₁.zero_mem)
  exact not_isUnitIn_localizationAt_of_mem A q hq x hx ⟨le_localizationAt A q x.2, hx0, hle (Algebra.subset_adjoin (Set.mem_union_right _ ⟨x, hn, rfl⟩))⟩

noncomputable def modelPointOfFormModel (π : IdealSheaf vk K) (S : Subalgebra vk.integer K) : Ideal S :=
  Ideal.span {y : S | (y : K) ∈ monomials π S ∧ ¬ IsUnitIn S (y : K)}

def strataComplexPoints (π : IdealSheaf vk K) (S : Subalgebra vk.integer K) : Set K := {x | ∃ h : x ∈ S, (⟨x, h⟩ : S) ∈ modelPointOfFormModel π S}

theorem mul_mem_restrictSet (π : IdealSheaf vk K) (S : Subalgebra vk.integer K) {r x : K} (hr : r ∈ S) (hx : x ∈ strataComplexPoints π S) : (r * x) ∈ strataComplexPoints π S := by
  obtain ⟨h, hm⟩ := hx
  exact ⟨S.mul_mem hr h, (modelPointOfFormModel π S).mul_mem_left (⟨r, hr⟩ : S) hm⟩

theorem add_mem_restrictSet (π : IdealSheaf vk K) (S : Subalgebra vk.integer K) {x y : K} (hx : x ∈ strataComplexPoints π S) (hy : y ∈ strataComplexPoints π S) : (x + y) ∈ strataComplexPoints π S := by
  obtain ⟨h, hm⟩ := hx
  obtain ⟨h', hm'⟩ := hy
  exact ⟨S.add_mem h h', (modelPointOfFormModel π S).add_mem hm hm'⟩

theorem zero_mem_restrictSet (π : IdealSheaf vk K) (S : Subalgebra vk.integer K) : 0 ∈ strataComplexPoints π S := ⟨S.zero_mem, (modelPointOfFormModel π S).zero_mem⟩

def modelSpaceOfFormModel {r m : ℕ} (t : Fin m → Fin r → kˣ) : Set (k × (Fin r → ℤ)) := {q | q ∈ polytopeMonoid vk t ∧ q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∈ polytopeMonoid vk t}

theorem stratumValuation_one {r m : ℕ} (t : Fin m → Fin r → kˣ) : ((1 : k), (0 : Fin r → ℤ)) ∈ modelSpaceOfFormModel (vk := vk) t := by
  have h : ((1 : k), (0 : Fin r → ℤ)) ∈ polytopeMonoid vk t := fun s => by simp
  exact ⟨h, one_ne_zero, by simpa using h⟩

theorem stratumValuation_mul {r m : ℕ} (t : Fin m → Fin r → kˣ) : ∀ a ∈ modelSpaceOfFormModel (vk := vk) t, ∀ b ∈ modelSpaceOfFormModel (vk := vk) t, (a.1 * b.1, a.2 + b.2) ∈ modelSpaceOfFormModel (vk := vk) t := by
  rintro a ⟨ha, ha0, hai⟩ b ⟨hb, hb0, hbi⟩
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid ha hb, mul_ne_zero ha0 hb0, ?_⟩
  have h := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid hai hbi
  have e : ((a.1 * b.1)⁻¹, -(a.2 + b.2)) = ((a.1⁻¹ * b.1⁻¹, -a.2 + -b.2) : k × (Fin r → ℤ)) := by
    rw [mul_inv, neg_add]
  show ((a.1 * b.1)⁻¹, -(a.2 + b.2)) ∈ polytopeMonoid vk t
  rw [e]; exact h

theorem stratumValuation_face {r m : ℕ} (t : Fin m → Fin r → kˣ) : ∀ a ∈ polytopeMonoid vk t, ∀ b ∈ polytopeMonoid vk t, (a.1 * b.1, a.2 + b.2) ∈ modelSpaceOfFormModel (vk := vk) t → a ∈ modelSpaceOfFormModel (vk := vk) t := by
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

theorem stratum_isPrime [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : SpecLocalizationProperties vk) (hGC : LogChartNearGoodPoint vk) (hMF : MonomialEqUnitMulTerm vk) (hMQ : TermMemMonomialsAndNonUnitIff vk) (hFP : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.FaceRadicalPrime vk) (hCF : FaceIdealPrime vk)
    (π : IdealSheaf vk K) (hgen : ∀ A : Subalgebra vk.integer K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → ∃ G : Set K, G.Finite ∧ IsGeneratedOn A π G)
    (S : Subalgebra vk.integer K) (hpt : IsPoint S) (hπS : π S ⊆ S) (C' : LogCoordinates S (π S)) : (modelPointOfFormModel π S).IsPrime := by
  classical
  set F := modelSpaceOfFormModel (vk := vk) C'.t with hFdef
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
  obtain ⟨pF, hpF, hmem, hspan⟩ := hCF K _ _ _ C'.e C'.monoid F C'.y C'.W hOM hind hFQ (stratumValuation_one C'.t) (fun q hq => hq.2.1)
    (stratumValuation_mul C'.t) (stratumValuation_face C'.t)
  have hPA' : P₀ ≤ A := hPA
  let _ : Algebra P₀ A := (Subalgebra.inclusion hPA').toRingHom.toAlgebra
  have : Algebra.Etale P₀ A := hE
  have htP : ∀ q ∈ C'.monoid, monomialTerm C'.e q ∈ P₀ := fun q hq => Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))
  set I := pF.map (algebraMap P₀ A) with hIdef
  have hIrad : I.IsRadical := EtaleReduced.map_isRadical_of_etale pF
  have hmonoP : ∀ q ∈ C'.monoid, q ∉ F → monomialTerm C'.e q ∈ strataComplexPoints π S := by
    intro q hq hqF
    by_cases hq0 : q.1 = 0
    · have : monomialTerm C'.e q = 0 := by simp [monomialTerm, hq0]
      rw [this]; exact zero_mem_restrictSet π S
    · obtain ⟨hM, hN⟩ := hMQ K π S hpt' hπS C' q hq hq0
      exact ⟨hM.1, Ideal.subset_span ⟨hM, (hN.2 fun hi => hqF ⟨hq, hq0, hi⟩).2⟩⟩
  have hform : ∀ m : S, (m : K) ∈ monomials π S → ¬ IsUnitIn S (m : K) → ∃ q ∈ C'.monoid, q.1 ≠ 0 ∧ q ∉ F ∧ IsUnitIn S ((m : K) / monomialTerm C'.e q) := by
    intro m hmM hmU
    obtain ⟨q, hq, hq0, hu⟩ := hMF K π S hpt' C' m hmM
    refine ⟨q, hq, hq0, fun hqF => hmU ?_, hu⟩
    obtain ⟨hM, hN⟩ := hMQ K π S hpt' hπS C' q hq hq0
    have hU : IsUnitIn S (monomialTerm C'.e q) := by
      by_contra hn
      exact hN.1 ⟨hM.1, hn⟩ hqF.2.2
    have e : (m : K) = (m : K) / monomialTerm C'.e q * monomialTerm C'.e q := by
      rw [div_mul_cancel₀ _ hU.2.1]
    rw [e]; exact isUnitIn_mul_of_mem_stratum hu hU
  have K1 : ∀ z : A, z ∈ I → (z : K) ∈ strataComplexPoints π S := by
    intro z hz
    have hz' : z ∈ Ideal.span ((algebraMap P₀ A) '' (pF : Set P₀)) := hz
    clear hz
    induction hz' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      show (w : K) ∈ strataComplexPoints π S
      have hw' := hspan hw
      clear hw
      induction hw' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, haF, hxa⟩ := hx
        rw [hxa]; exact hmonoP a ha haF
      | zero => exact zero_mem_restrictSet π S
      | add x y _ _ hx hy => exact add_mem_restrictSet π S hx hy
      | smul c x _ hx => exact mul_mem_restrictSet π S (hAR (hPA' c.2)) hx
    | zero => exact zero_mem_restrictSet π S
    | add x y _ _ hx hy => exact add_mem_restrictSet π S hx hy
    | smul c x _ hx => exact mul_mem_restrictSet π S (hAR c.2) hx
  have K2 : ∀ m : S, m ∈ modelPointOfFormModel π S → ∃ t : A, t ∉ q₀ ∧ ∃ w : A, w ∈ I ∧ (w : K) = m * t := by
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
  have hRad : ∀ x : S, ∀ n : ℕ, x ^ n ∈ modelPointOfFormModel π S → x ∈ modelPointOfFormModel π S := by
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
    obtain ⟨h1, h2⟩ := mul_mem_restrictSet π S (hinvR _ (hq₀mul _ _ hs' ht)) (K1 _ hat')
    have e : ((s' * t : A) : K)⁻¹ * ((a * t : A) : K) = x := by
      have := hne t ht
      push_cast; rw [hx]; field_simp
    have : (⟨_, h1⟩ : S) = x := Subtype.ext e
    rw [← this]; exact h2
  obtain ⟨η₀, hη₀, hchar⟩ := hFP K π S hpt' C' F hFQ (stratumValuation_one C'.t) (stratumValuation_mul C'.t) (stratumValuation_face C'.t)
  obtain ⟨q, hq, rfl⟩ := hη₀
  have hle1 : modelPointOfFormModel π S ≤ q := by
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
  have hle2 : q ≤ modelPointOfFormModel π S := by
    intro x hx
    by_contra hxP
    have hdisj : Disjoint ((modelPointOfFormModel π S : Set S)) (Submonoid.powers x) := by
      rw [Set.disjoint_left]
      rintro y hy ⟨n, rfl⟩
      exact hxP (hRad x n hy)
    obtain ⟨p₁, hp₁, hPp₁, hdisj₁⟩ := Ideal.exists_le_prime_disjoint _ _ hdisj
    have hcond : ∀ a ∈ C'.monoid, a.1 ≠ 0 → a ∉ F → ¬ IsUnitIn (localizationAt S p₁) (monomialTerm C'.e a) := by
      intro a ha _ haF
      obtain ⟨h1, h2⟩ := hmonoP a ha haF
      exact not_isUnitIn_localizationAt_of_mem S p₁ hp₁ ⟨_, h1⟩ (hPp₁ h2)
    have hle := (hchar _ ⟨p₁, hp₁, rfl⟩).1 hcond
    have hqp := stratum_le_of_localization_le hq hle
    exact Set.disjoint_left.1 hdisj₁ (hqp hx) (Submonoid.mem_powers x)
  rw [le_antisymm hle1 hle2]; exact hq
end

end Desingularization.SemistableReduction.LevelIdeals
