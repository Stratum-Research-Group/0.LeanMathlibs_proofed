import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.WildInertia.ExistenceOfExtension
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GaussNormBounds.Unramified
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.FieldTowers
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem minpoly_coeff_integral [IsAlgClosed Ω] {K : IntermediateField k Ω} (hK : HasIsomorphicValueGroup w K) {θ : Ω} (hint : IsIntegral K θ)
    (h1 : w θ ≤ 1) : HasIntegralCoeffs w (minpoly K θ) := by
  intro i
  have hs : ((minpoly K θ).map (algebraMap K Ω)).Splits := IsAlgClosed.splits _
  have e := hs.eq_prod_roots_of_monic ((minpoly.monic hint).map _)
  have hP : IsIntegralAtPrime w ((minpoly K θ).map (algebraMap K Ω)) := by
    rw [e]
    refine Multiset.prod_induction (IsIntegralAtPrime w) _ (fun _ _ => IsIntegralAtPrime.mul) coeffIntegral_one ?_
    intro q hq
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
    refine coeffIntegral_X_sub_C ?_
    rw [mem_roots (Polynomial.map_monic_ne_zero (minpoly.monic hint)), IsRoot, eval_map, ← aeval_def] at hr
    rw [hK θ r hint hr]
    exact h1
  have := hP i
  rwa [coeff_map] at this

theorem exists_primitive_element [CharZero k] [IsAlgClosed Ω] : ExistsSimpleGeneratorOfUnramified (k := k) w := by
  intro K θ hK ⟨hint, h1, hd⟩
  refine ⟨le_sup_left, fun s hs => ⟨θ, ?_, hint, minpoly_coeff_integral hK hint h1, fun x hx => ?_⟩⟩
  · exact (le_sup_right : k⟮θ⟯ ≤ K ⊔ k⟮θ⟯) (mem_adjoin_simple_self k θ)
  · obtain ⟨P, hPd, rfl⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeparableValuationBounds.mem_sup_adjoin_simple hint (hs x hx).1
    refine ⟨P, 1, fun j => ?_, fun j => ?_, by simp, by simp⟩
    · exact (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ShapeInvariance.lagrange_interpolate_eq K hK θ (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ThinThickDichotomy.separable_of_integral hint) h1 hd P hPd j).trans (hs _ hx).2
    · rw [coeff_one]
      split_ifs <;> simp

theorem IsFieldTower.cons {K K' M : IntermediateField k Ω} (h : simpleGenerator w K K') (h' : IsFieldTower w K' M) : IsFieldTower w K M := by
  induction h' with
  | refl => exact IsFieldTower.step (IsFieldTower.refl K) h
  | step _ h2 ih => exact IsFieldTower.step ih h2

def subtower (E K : IntermediateField k Ω) (h : E ≤ K) : Submodule E Ω where
  carrier := K
  add_mem' := K.add_mem
  zero_mem' := K.zero_mem
  smul_mem' := fun c x hx => by
    rw [Algebra.smul_def]; exact K.mul_mem (h c.2) hx

theorem tower_finite [CharZero k] [IsAlgClosed Ω] {p : ℕ} (hUS : ExistsSimpleGeneratorOfUnramified (k := k) w) (hUE : ExistsUnramifiedExtension (k := k) w)
    (hKE : ExistsKummerExtension (k := k) w p) (hA1 : KummerExtension.simpleGenerator (k := k) w p) (hUp : IsomorphismLifts k Ω w) : IsFiniteFieldTower (k := k) w := by
  intro E M hE hM
  have hEM := hM.le
  obtain ⟨M', hM', hfd, -⟩ := hM.exists_witness
  have hfdM : FiniteDimensional E (subtower E M hEM) := by
    have : FiniteDimensional E (M'.toSubalgebra.toSubmodule) := hfd
    refine Submodule.finiteDimensional_of_le (S₂ := M'.toSubalgebra.toSubmodule) ?_
    intro x hx
    have : x ∈ M := hx
    rw [hM'] at this
    exact this
  have hintM : ∀ a ∈ M, IsIntegral E a := by
    intro a ha
    rw [hM'] at ha
    exact (Algebra.IsIntegral.isIntegral (R := E) (⟨a, ha⟩ : M')).map (IsScalarTower.toAlgHom E M' Ω)
  have key : ∀ (n : ℕ) (K : IntermediateField k Ω) (hEK : E ≤ K), K ≤ M →
      Module.finrank E (subtower E M hEM) - Module.finrank E (subtower E K hEK) ≤ n → IsFieldTower w K M := by
    intro n
    induction n with
    | zero =>
      intro K hEK hKM hn
      have hle : subtower E K hEK ≤ subtower E M hEM := hKM
      have : subtower E K hEK = subtower E M hEM :=
        Submodule.eq_of_le_of_finrank_le hle (Nat.sub_eq_zero_iff_le.1 (Nat.le_zero.1 hn))
      have hKM' : K = M := SetLike.ext' (congrArg (fun S : Submodule E Ω => (S : Set Ω)) this)
      rw [hKM']
      exact IsFieldTower.refl M
    | succ n ih =>
      intro K hEK hKM hn
      by_cases hne : K = M
      · rw [hne]
        exact IsFieldTower.refl M
      have hK : HasIsomorphicValueGroup w K := (hUp E hE).2 K hEK fun a ha => hintM a (hKM ha)
      have hFN : IsFiniteNormalFieldTower K M := hM.of_le hEK hKM
      obtain ⟨y, hyM, hyK, hS⟩ : ∃ y ∈ M, y ∉ K ∧ simpleGenerator w K (K ⊔ k⟮y⟯) := by
        by_cases hI : IsInert w K M
        · obtain ⟨m, b, hbM, hbK, hb⟩ := hKE K M hK hFN hI hne
          exact ⟨b, hbM, hbK, hA1 m K b hb⟩
        · obtain ⟨θ, hθM, hθK, hθ⟩ := hUE K M hK hFN hI
          exact ⟨θ, hθM, hθK, hUS K θ hK hθ⟩
      have hK'M : K ⊔ k⟮y⟯ ≤ M := sup_le hKM (by rw [adjoin_simple_le_iff]; exact hyM)
      have hEK' : E ≤ K ⊔ k⟮y⟯ := hEK.trans le_sup_left
      refine IsFieldTower.cons hS (ih _ hEK' hK'M ?_)
      have hlt : subtower E K hEK < subtower E (K ⊔ k⟮y⟯) hEK' := by
        refine lt_of_le_of_ne (fun x hx => (le_sup_left : K ≤ K ⊔ k⟮y⟯) hx) fun h => hyK ?_
        have : y ∈ subtower E (K ⊔ k⟮y⟯) hEK' := (le_sup_right : k⟮y⟯ ≤ K ⊔ k⟮y⟯) (mem_adjoin_simple_self k y)
        rw [← h] at this
        exact this
      have hle : subtower E (K ⊔ k⟮y⟯) hEK' ≤ subtower E M hEM := hK'M
      have : FiniteDimensional E (subtower E (K ⊔ k⟮y⟯) hEK') := Submodule.finiteDimensional_of_le hle
      have h1 := Submodule.finrank_lt_finrank_of_lt hlt
      have h2 := Submodule.finrank_mono hle
      omega
  exact key _ E le_rfl hEM le_rfl

theorem of_tower [CharZero k] [IsAlgClosed Ω] (hHS : ExistsSimpleGeneratorOfHenselization (k := k) w) (hFiniteFieldTower : IsFiniteFieldTower (k := k) w)
    (hB : HenselizationUniversalProperty k Ω w) (hIso : HenselizationHasIsomorphicValueGroup k Ω w) (L : IntermediateField k Ω) : towerUnion w L := by
  letI : Algebra L Ω := L.toAlgebra
  letI : Module.IsTorsionFree L Ω := DivisionSemiring.to_moduleIsTorsionFree
  obtain ⟨E, hE⟩ := (hB L).1
  have hLE : L ≤ E := fun x hx => by rw [← SetLike.mem_coe, hE]; exact (hB L).2.1 hx
  have hEa : E ≤ algClosure L := fun x hx => by
    rw [← SetLike.mem_coe, hE] at hx
    exact mem_closure.2 hx.1.isIntegral.isAlgebraic
  have hFN : ∀ g : L[X], g ≠ 0 → IsFiniteNormalFieldTower E (E ⊔ adjoin k (g.rootSet Ω)) := fun g hg => by
    refine ⟨g.map (inclusion hLE).toRingHom, (Polynomial.map_ne_zero_iff (RingHom.injective _)).2 hg, ?_⟩
    have hS : (g.map (inclusion hLE).toRingHom).rootSet Ω = g.rootSet Ω := by
      simp only [rootSet, aroots, Polynomial.map_map]
      rfl
    rw [hS, restrictScalars_adjoin_eq_sup]
  refine ⟨{M | ∃ g : L[X], g ≠ 0 ∧ M = E ⊔ adjoin k (g.rootSet Ω)}, ⟨_, 1, one_ne_zero, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨g₁, h₁, rfl⟩ _ ⟨g₂, h₂, rfl⟩
    refine ⟨_, ⟨g₁ * g₂, mul_ne_zero h₁ h₂, rfl⟩, ?_, ?_⟩
    · refine sup_le_sup_left (adjoin.mono _ _ _ fun x hx => ?_) _
      rw [mem_rootSet] at hx ⊢
      exact ⟨mul_ne_zero h₁ h₂, by rw [map_mul, hx.2, zero_mul]⟩
    · refine sup_le_sup_left (adjoin.mono _ _ _ fun x hx => ?_) _
      rw [mem_rootSet] at hx ⊢
      exact ⟨mul_ne_zero h₁ h₂, by rw [map_mul, hx.2, mul_zero]⟩
  · rintro _ ⟨g, hg, rfl⟩
    refine ⟨IsFieldTower.cons (hHS L E hE) (hFiniteFieldTower E _ (hIso L E hE) (hFN g hg)), sup_le hEa ?_⟩
    rw [adjoin_le_iff]
    intro x hx
    rw [mem_rootSet] at hx
    exact mem_closure.2 ⟨g, hx.1, hx.2⟩
  · intro x hx
    have hx' := (mem_closure.1 hx).isIntegral
    refine ⟨_, ⟨minpoly L x, minpoly.ne_zero hx', rfl⟩, ?_⟩
    refine (le_sup_right : adjoin k ((minpoly L x).rootSet Ω) ≤ _) (subset_adjoin _ _ ?_)
    rw [mem_rootSet]
    exact ⟨minpoly.ne_zero hx', minpoly.aeval L x⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.FieldTowers
