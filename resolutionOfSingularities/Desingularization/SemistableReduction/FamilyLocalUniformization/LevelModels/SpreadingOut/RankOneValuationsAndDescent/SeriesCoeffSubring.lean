import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.MoveOfLevel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NoetherianSubfieldIntegers
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.DefinedOverMonotone
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleDescentToSubring
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormallyUnramifiedOrderIdeal
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent

variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem moveIsOfLevel_of_le {σ : Type} (τ : K →ₐ[g.Eb] MvPowerSeries σ K) {L L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} (hL : Desingularization.SemistableReduction.LevelSubrings.MoveIsOfLevel L (⇑τ)) (hLL : L ≤ L') :
    Desingularization.SemistableReduction.LevelSubrings.MoveIsOfLevel L' (⇑τ) := by
  intro y' d
  obtain ⟨n, c, h, hc, hrep⟩ := Desingularization.SemistableReduction.LevelSubrings.form_eq_baseChange_of_le kk g K L L' hLL y'
  rw [hrep, map_sum, map_sum]
  refine RingHom.mem_fieldRange.mp (sum_mem fun i _ => ?_)
  have h1 : τ (algebraMap g.Eb K (c i) * L.incl (h i)) = C (algebraMap g.Eb K (c i)) * τ (L.incl (h i)) := by
    rw [map_mul]
    congr 1
    rw [τ.commutes (c i), MvPowerSeries.algebraMap_apply]
  rw [h1, coeff_C_mul]
  obtain ⟨z, hz⟩ := L'.base (c i) (hc i)
  obtain ⟨t, ht⟩ := hL (h i) d
  exact mul_mem (RingHom.mem_fieldRange.mpr ⟨z, hz⟩) (hLL.2 (RingHom.mem_fieldRange.mpr ⟨t, ht⟩))

noncomputable def seriesCoeffInSubring {σ : Type} (R₀ : Subring K) : Subring (MvPowerSeries σ K) := (MvPowerSeries.map R₀.subtype).range

theorem mem_seriesCoeffInSubring_iff {σ : Type} (R₀ : Subring K) (F : MvPowerSeries σ K) : F ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.seriesCoeffInSubring R₀ ↔ ∀ d, coeff d F ∈ R₀ := by
  constructor
  · rintro ⟨G, rfl⟩ d
    rw [coeff_map]; exact (coeff d G).2
  · intro h
    let G : MvPowerSeries σ R₀ := fun d => ⟨coeff d F, h d⟩
    refine ⟨G, ?_⟩
    ext d
    rw [coeff_map]; rfl

def levelSubalgebraIncl (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) : L.comapSubalgebra A →+* K := L.incl.comp (L.comapSubalgebra A).val.toRingHom

theorem levelSubalgebraIncl_injective (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) : Function.Injective (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.levelSubalgebraIncl L A) :=
  L.incl.injective.comp Subtype.val_injective

theorem mem_range_levelSubalgebraIncl_iff (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (x : K) :
    x ∈ Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.levelSubalgebraIncl L A) ↔ x ∈ A ∧ x ∈ L.incl.fieldRange := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.2, RingHom.mem_fieldRange.mpr ⟨a, rfl⟩⟩
  · rintro ⟨hA, hx⟩
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.mp hx
    exact ⟨⟨y, hA⟩, rfl⟩

theorem eventually_exists_etale_model {σ : Type} [Finite σ] (τ : K →ₐ[g.Eb] MvPowerSeries σ K) (A : Subalgebra g.vE.integer K)
    (B : Subalgebra g.vE.integer (MvPowerSeries σ K)) (t : MvPolynomial σ A →+* B) (L₀ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (hM : Desingularization.SemistableReduction.LevelSubrings.MoveIsOfLevel L₀ (⇑τ))
    (hK : ∀ f ∈ (A : Set K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (A : Set K) (τ f)) (hB : ∀ b ∈ B, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (A : Set K) b)
    (hX : ∀ i, (t (MvPolynomial.X i) : MvPowerSeries σ K) = X i) (hC : ∀ a : A, (t (MvPolynomial.C a) : MvPowerSeries σ K) = τ a)
    (ht : t.Etale) (F : Finset B) :
    ∃ (L₁ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (Y : Set B), L₀ ≤ L₁ ∧ Y.Finite ∧ Subring.closure (Set.range t ∪ Y) = ⊤ ∧ ∀ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L₁ ≤ L →
      ∃ (B' : Type u) (_ : CommRing B') (t' : MvPolynomial σ (L.comapSubalgebra A) →+* B') (φ : B' →+* B), t'.Etale ∧
        (∀ i, (φ (t' (MvPolynomial.X i)) : MvPowerSeries σ K) = X i) ∧
        (∀ a, (φ (t' (MvPolynomial.C a)) : MvPowerSeries σ K) = τ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.levelSubalgebraIncl L A a)) ∧
        (∀ b ∈ F, b ∈ Set.range φ) ∧ (∀ y ∈ Y, y ∈ Set.range φ) ∧
        (∀ a d, coeff d (τ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.levelSubalgebraIncl L A a)) ∈ Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.levelSubalgebraIncl L A)) ∧
        ∀ z d, coeff d (φ z : MvPowerSeries σ K) ∈ Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.levelSubalgebraIncl L A) := by
  classical
  obtain ⟨S, Y, hSf, hYf, hcl, hdesc⟩ := Desingularization.SemistableReduction.LevelSubrings.EtaleDescent.exists_etale_descent_to_subring t ht F
  let s : Finset K := (hSf.toFinset.biUnion fun p => p.coeffs.image fun a : A => (a : K)) ∪
    hYf.toFinset.image fun y : B => constantCoeff (y : MvPowerSeries σ K)
  obtain ⟨L₁, h01, hs⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_forall_mem_range_embedding Desingularization.SemistableReduction.LevelSubrings.formsDirected L₀ s
  refine ⟨L₁, Y, h01, hYf, hcl, fun L hL => ?_⟩
  have hsL : ∀ x ∈ s, x ∈ L.incl.fieldRange := fun x hx => by
    obtain ⟨y, hy⟩ := hs x hx
    exact hL.2 (RingHom.mem_fieldRange.mpr ⟨y, hy⟩)
  have hML : Desingularization.SemistableReduction.LevelSubrings.MoveIsOfLevel L (⇑τ) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.moveIsOfLevel_of_le τ hM (h01.trans hL)
  let i : MvPolynomial σ (L.comapSubalgebra A) →+* MvPolynomial σ A := MvPolynomial.map (L.comapSubalgebraHom A)
  have hdn : Function.Injective (L.comapSubalgebraHom A) := fun a b hab =>
    Subtype.ext (L.incl.injective (congrArg (fun z : A => (z : K)) hab))
  have hτio : ∀ a d, coeff d (τ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.levelSubalgebraIncl L A a)) ∈ Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.levelSubalgebraIncl L A) := fun a d =>
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.mem_range_levelSubalgebraIncl_iff L A _).mpr ⟨hK _ a.2 d, RingHom.mem_fieldRange.mpr (hML a d)⟩
  obtain ⟨B', _, t', φ, ht', hφt, hF, hY, hφcl⟩ := hdesc (MvPolynomial σ (L.comapSubalgebra A)) i (MvPolynomial.map_injective _ hdn) (by
    intro p hp
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    have : (a : K) ∈ s := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hSf.mem_toFinset.mpr hp,
      Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩)
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp (hsL _ this)
    exact ⟨⟨y, by show L.incl y ∈ A; rw [hy]; exact a.2⟩, Subtype.ext hy⟩)
  have hφt' : ∀ p, φ (t' p) = t (i p) := fun p => RingHom.congr_fun hφt p
  have hX' : ∀ j, (φ (t' (MvPolynomial.X j)) : MvPowerSeries σ K) = X j := fun j => by
    rw [hφt']; simp only [i, MvPolynomial.map_X]; exact hX j
  have hC' : ∀ a, (φ (t' (MvPolynomial.C a)) : MvPowerSeries σ K) = τ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.levelSubalgebraIncl L A a) := fun a => by
    rw [hφt']; simp only [i, MvPolynomial.map_C]; exact hC _
  refine ⟨B', inferInstance, t', φ, ht', hX', hC', hF, hY, hτio, ?_⟩
  let φK : B' →+* MvPowerSeries σ K := B.val.toRingHom.comp φ
  have hbase : ∀ p d, coeff d (φK (t' p)) ∈ L.incl.fieldRange := by
    intro p
    refine (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.mem_seriesCoeffInSubring_iff L.incl.fieldRange.toSubring _).mp ?_
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.mem_seriesCoeffInSubring_iff]; intro d
      show coeff d (φ (t' (MvPolynomial.C a)) : MvPowerSeries σ K) ∈ _
      rw [hC']; exact ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.mem_range_levelSubalgebraIncl_iff L A _).mp (hτio a d)).2
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, map_mul]
      refine mul_mem hp ?_
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.mem_seriesCoeffInSubring_iff]; intro d
      show coeff d (φ (t' (MvPolynomial.X j)) : MvPowerSeries σ K) ∈ _
      rw [hX', coeff_X]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
  have hconst : ∀ z, constantCoeff (φK z) ∈ L.incl.fieldRange := by
    intro z
    have hle : Subring.closure (Set.range (t.comp i) ∪ Y) ≤
        L.incl.fieldRange.toSubring.comap ((constantCoeff (σ := σ) (R := K)).comp B.val.toRingHom) := by
      rw [Subring.closure_le]
      rintro w (⟨p, rfl⟩ | hw)
      · have := hbase p 0
        rw [coeff_zero_eq_constantCoeff_apply] at this
        show constantCoeff ((t (i p) : B) : MvPowerSeries σ K) ∈ L.incl.fieldRange
        rw [← hφt']; exact this
      · exact hsL _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hYf.mem_toFinset.mpr hw, rfl⟩))
    exact hle (hφcl z)
  have hU : t'.FormallyUnramified := by
    let _ := t'.toAlgebra
    have : Algebra.Etale (MvPolynomial σ (L.comapSubalgebra A)) B' := ht'
    exact (inferInstance : Algebra.FormallyUnramified (MvPolynomial σ (L.comapSubalgebra A)) B')
  intro z d
  exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.mem_range_levelSubalgebraIncl_iff L A _).mpr ⟨hB _ (φ z).2 d, Desingularization.SemistableReduction.LevelSubrings.EtaleDescent.coeff_mem_of_formallyUnramified L.incl.fieldRange t' hU φK hbase hconst z d⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent
