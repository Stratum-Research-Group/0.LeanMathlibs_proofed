import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ToricVerticalPoints.CellFaceGenerators
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
open scoped BigOperators
namespace Desingularization.SemistableReduction.CellComplexes.StrataCells
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

open Classical in
noncomputable def monomialForm {V : ModelSpace vk K} {π : IdealSheaf vk K} {η : Subalgebra vk.integer K} {r : ℕ}
    (E : monomialLattice V π η ≃+ ((Fin r → ℤ) →+ ℤ)) (m : K) : (Fin r → ℤ) →+ ℤ :=
  if h : m ∈ monomials π η then E ⟨tropicalization V π η m, tropicalization_mem_monomialLattice h⟩ else 0

theorem monomialForm_of_mem_monomials {V : ModelSpace vk K} {π : IdealSheaf vk K} {η : Subalgebra vk.integer K} {r : ℕ}
    (E : monomialLattice V π η ≃+ ((Fin r → ℤ) →+ ℤ)) {m : K} (h : m ∈ monomials π η) :
    monomialForm E m = E ⟨tropicalization V π η m, tropicalization_mem_monomialLattice h⟩ := by
  classical
  unfold monomialForm
  rw [dif_pos h]

theorem monomialForm_cone_of_latticeEquiv (hT : PullbackMonomialsLocallyToric vk) (hI : IdealSheafProperties vk) {X : ModelSpace vk K} {π₀ : IdealSheaf vk K} {V : ModelSpace vk K}
    (hG : IsGoodAtVerticalPoints X π₀ V) {η : Subalgebra vk.integer K} (hη : η ∈ V) {r : ℕ}
    (E : monomialLattice V (pullback X π₀) η ≃+ ((Fin r → ℤ) →+ ℤ)) (w : componentsThrough V (pullback X π₀) η → Fin r → ℤ)
    (hE : ∀ (l : monomialLattice V (pullback X π₀) η) ξ, E l (w ξ) = (l : componentsThrough V (pullback X π₀) η → ℤ) ξ) :
    (∀ m ∈ monomials (pullback X π₀) η, ∀ ξ, monomialForm E m (w ξ) = ord (pullback X π₀) ξ.1 m) ∧
      (∀ m ∈ monomials (pullback X π₀) η, ∀ m' ∈ monomials (pullback X π₀) η,
        monomialForm E (m * m') = monomialForm E m + monomialForm E m' ∧ (monomialForm E m = monomialForm E m' ↔ IsUnitIn η (m / m'))) ∧
      (∀ φ, ∃ m ∈ monomials (pullback X π₀) η, ∃ m' ∈ monomials (pullback X π₀) η, φ = monomialForm E m - monomialForm E m') ∧
      (∀ φ, (∀ ξ, 0 ≤ φ (w ξ)) ↔ ∃ m ∈ monomials (pullback X π₀) η, monomialForm E m = φ) := by
  classical
  have hev : ∀ m (h : m ∈ monomials (pullback X π₀) η), monomialForm E m = E ⟨tropicalization V (pullback X π₀) η m, tropicalization_mem_monomialLattice h⟩ :=
    fun m h => monomialForm_of_mem_monomials E h
  have hmξ : ∀ {m : K} (ξ : componentsThrough V (pullback X π₀) η), m ∈ monomials (pullback X π₀) η → m ∈ monomials (pullback X π₀) ξ.1 :=
    fun ξ hm => Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.MonomialPullback.mem_monomials_of_le hI hG hη ξ.2.1 ξ.2.2.1 hm
  have hpt : ∀ ξ : componentsThrough V (pullback X π₀) η, IsPoint ξ.1 := fun ξ => BoundaryOrders.isPoint_of_mem hG.2.2.1 ξ.2.1
  have h1 : (1 : K) ∈ monomials (pullback X π₀) η := Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.MonomialPullback.one_mem_monomials hI hG hη
  have tmul : ∀ {m m' : K}, m ∈ monomials (pullback X π₀) η → m' ∈ monomials (pullback X π₀) η →
      tropicalization V (pullback X π₀) η (m * m') = tropicalization V (pullback X π₀) η m + tropicalization V (pullback X π₀) η m' := by
    intro m m' hm hm'
    funext ξ
    exact OrderFunction.ord_mul hT (hpt ξ) ξ.2.2.2 (hmξ ξ hm) (hmξ ξ hm')
  have tdiv : ∀ {m m' : K}, m ∈ monomials (pullback X π₀) η → m' ∈ monomials (pullback X π₀) η →
      tropicalization V (pullback X π₀) η (m / m') = tropicalization V (pullback X π₀) η m - tropicalization V (pullback X π₀) η m' := by
    intro m m' hm hm'
    funext ξ
    exact OrderFunction.ord_div hT (hpt ξ) ξ.2.2.2 (hmξ ξ hm) (hmξ ξ hm')
  have tone : tropicalization V (pullback X π₀) η 1 = 0 := by
    funext ξ
    exact OrderFunction.ord_one hT (hpt ξ) ξ.2.2.2 (hmξ ξ h1)
  have hdiv : ∀ {m m' : K}, m ∈ monomials (pullback X π₀) η → m' ∈ monomials (pullback X π₀) η →
      (m / m' ∈ η ↔ ∀ ξ : componentsThrough V (pullback X π₀) η,
        tropicalization V (pullback X π₀) η m' ξ ≤ tropicalization V (pullback X π₀) η m ξ) := by
    intro m m' hm hm'
    rw [hT.div K X π₀ V hG η hη m' hm' m hm]
    exact ⟨fun h ξ => h ξ.1 ξ.2, fun h ξ hξ => h ⟨ξ, hξ⟩⟩
  have hEsub : ∀ {m m' : K} (hm : m ∈ monomials (pullback X π₀) η) (hm' : m' ∈ monomials (pullback X π₀) η),
      monomialForm E m - monomialForm E m' =
      E ⟨tropicalization V (pullback X π₀) η m - tropicalization V (pullback X π₀) η m',
        sub_mem (tropicalization_mem_monomialLattice hm) (tropicalization_mem_monomialLattice hm')⟩ := by
    intro m m' hm hm'
    rw [hev m hm, hev m' hm', ← map_sub]
    rfl
  have hsp : ∀ l ∈ monomialLattice V (pullback X π₀) η, ∃ m ∈ monomials (pullback X π₀) η, ∃ m' ∈ monomials (pullback X π₀) η,
      l = tropicalization V (pullback X π₀) η m - tropicalization V (pullback X π₀) η m' := by
    intro l hl
    induction hl using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      exact ⟨m, hm, 1, h1, by rw [tone, sub_zero]⟩
    | zero => exact ⟨1, h1, 1, h1, by rw [sub_self]⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := ihx
      obtain ⟨c, hc, d, hd, rfl⟩ := ihy
      exact ⟨a * c, BoundaryOrders.mul_mem_monomials ha hc, b * d, BoundaryOrders.mul_mem_monomials hb hd, by
        rw [tmul ha hc, tmul hb hd]; abel⟩
    | neg x _ ih =>
      obtain ⟨a, ha, b, hb, rfl⟩ := ih
      exact ⟨b, hb, a, ha, by abel⟩
  have hform : ∀ φ : (Fin r → ℤ) →+ ℤ, ∃ m ∈ monomials (pullback X π₀) η, ∃ m' ∈ monomials (pullback X π₀) η,
      φ = monomialForm E m - monomialForm E m' := by
    intro φ
    obtain ⟨m, hm, m', hm', hl⟩ := hsp _ (E.symm φ).2
    refine ⟨m, hm, m', hm', ?_⟩
    rw [hEsub hm hm']
    apply E.symm.injective
    rw [AddEquiv.symm_apply_apply]
    exact Subtype.ext hl
  refine ⟨?_, ?_, hform, ?_⟩
  · intro m hm ξ
    rw [hev m hm, hE]
    rfl
  · intro m hm m' hm'
    refine ⟨?_, ?_⟩
    · rw [hev _ (BoundaryOrders.mul_mem_monomials hm hm'), hev m hm, hev m' hm', ← map_add]
      congr 1
      exact Subtype.ext (tmul hm hm')
    · rw [hev m hm, hev m' hm', E.injective.eq_iff, Subtype.mk.injEq]
      constructor
      · intro h
        have a1 : m / m' ∈ η := (hdiv hm hm').2 fun ξ => by rw [h]
        have a2 : m' / m ∈ η := (hdiv hm' hm).2 fun ξ => by rw [h]
        exact ⟨a1, div_ne_zero hm.2.1 hm'.2.1, by rw [inv_div]; exact a2⟩
      · rintro ⟨a1, -, a2⟩
        rw [inv_div] at a2
        have b1 := (hdiv hm hm').1 a1
        have b2 := (hdiv hm' hm).1 a2
        funext ξ
        exact le_antisymm (b2 ξ) (b1 ξ)
  · intro φ
    constructor
    · intro hφ
      obtain ⟨m, hm, m', hm', hφe⟩ := hform φ
      have hd : m / m' ∈ η := by
        refine (hdiv hm hm').2 fun ξ => ?_
        have := hφ ξ
        rw [hφe, AddMonoidHom.sub_apply, hev m hm, hev m' hm', hE, hE] at this
        exact sub_nonneg.1 this
      refine ⟨m / m', BoundaryOrders.div_mem_monomials hm hm' hd, ?_⟩
      rw [hev _ (BoundaryOrders.div_mem_monomials hm hm' hd), hφe, hEsub hm hm']
      congr 1
      exact Subtype.ext (tdiv hm hm')
    · rintro ⟨m, hm, rfl⟩ ξ
      rw [hev m hm, hE]
      exact OrderFunction.ord_nonneg hT (hpt ξ) ξ.2.2.2 (hmξ ξ hm)

theorem exists_saturated_injective_faceMap_of_le (hT : PullbackMonomialsLocallyToric vk) (hI : IdealSheafProperties vk) {X : ModelSpace vk K} {π₀ : IdealSheaf vk K} {V : ModelSpace vk K}
    (hG : IsGoodAtVerticalPoints X π₀ V) {η η' : Subalgebra vk.integer K} (hη : η ∈ V) (hη' : η' ∈ V) (hle : η ≤ η')
    {r r' : ℕ}
    (E : monomialLattice V (pullback X π₀) η ≃+ ((Fin r → ℤ) →+ ℤ)) (w : componentsThrough V (pullback X π₀) η → Fin r → ℤ)
    (hE : ∀ (l : monomialLattice V (pullback X π₀) η) ξ, E l (w ξ) = (l : componentsThrough V (pullback X π₀) η → ℤ) ξ)
    (E' : monomialLattice V (pullback X π₀) η' ≃+ ((Fin r' → ℤ) →+ ℤ)) (w' : componentsThrough V (pullback X π₀) η' → Fin r' → ℤ)
    (hE' : ∀ (l : monomialLattice V (pullback X π₀) η') ξ, E' l (w' ξ) = (l : componentsThrough V (pullback X π₀) η' → ℤ) ξ) :
    ∃ gm : (Fin r' → ℤ) →+ (Fin r → ℤ),
      (∀ m ∈ monomials (pullback X π₀) η, ∀ x, monomialForm E m (gm x) = monomialForm E' m x) ∧ Function.Injective gm ∧
      (∀ (x : Fin r → ℤ) (a : ℤ), a ≠ 0 → (∃ y, gm y = a • x) → ∃ y, gm y = x) ∧
      ∀ ξ : componentsThrough V (pullback X π₀) η', gm (w' ξ) = w ⟨ξ.1, ξ.2.1, le_trans hle ξ.2.2.1, ξ.2.2.2⟩ := by
  classical
  have : Finite (componentsThrough V (pullback X π₀) η) := (hT.fin K X π₀ V hG η hη).to_subtype
  have : Finite (componentsThrough V (pullback X π₀) η') := (hT.fin K X π₀ V hG η' hη').to_subtype
  let inc : componentsThrough V (pullback X π₀) η' → componentsThrough V (pullback X π₀) η :=
    fun ξ => ⟨ξ.1, ξ.2.1, le_trans hle ξ.2.2.1, ξ.2.2.2⟩
  let pre : (componentsThrough V (pullback X π₀) η → ℤ) →+ (componentsThrough V (pullback X π₀) η' → ℤ) :=
    { toFun := fun f => f ∘ inc, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hpre : monomialLattice V (pullback X π₀) η ≤ (monomialLattice V (pullback X π₀) η').comap pre := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨m, hm, rfl⟩
    exact tropicalization_mem_monomialLattice (Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.MonomialPullback.mem_monomials_of_le hI hG hη hη' hle hm)
  let res : monomialLattice V (pullback X π₀) η →+ monomialLattice V (pullback X π₀) η' :=
    (pre.comp (monomialLattice V (pullback X π₀) η).subtype).codRestrict (monomialLattice V (pullback X π₀) η') (fun l => hpre l.2)
  have hres : ∀ (l : monomialLattice V (pullback X π₀) η) ξ,
      (res l : componentsThrough V (pullback X π₀) η' → ℤ) ξ = (l : componentsThrough V (pullback X π₀) η → ℤ) (inc ξ) :=
    fun _ _ => rfl
  have hsur : Function.Surjective res := by
    have hle' : monomialLattice V (pullback X π₀) η' ≤ (res.range).map (monomialLattice V (pullback X π₀) η').subtype := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ⟨m', hm', rfl⟩
      obtain ⟨m, hm, hu⟩ := (hT.gen K X π₀ V hG η hη η' hη' hle).2 m' hm'
      refine ⟨⟨tropicalization V (pullback X π₀) η' m, tropicalization_mem_monomialLattice (Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.MonomialPullback.mem_monomials_of_le hI hG hη hη' hle hm)⟩,
        ⟨⟨tropicalization V (pullback X π₀) η m, tropicalization_mem_monomialLattice hm⟩, rfl⟩, ?_⟩
      show tropicalization V (pullback X π₀) η' m = tropicalization V (pullback X π₀) η' m'
      funext ξ
      have hu' : IsUnitIn ξ.1 (m' / m) := BoundaryOrders.isUnitIn_of_le ξ.2.2.1 hu
      exact (OrderFunction.ord_eq_of_isUnitIn_div hT (BoundaryOrders.isPoint_of_mem hG.2.2.1 ξ.2.1) ξ.2.2.2 hm.2.1 hu').symm
    intro l'
    obtain ⟨y, ⟨x, rfl⟩, hy⟩ := hle' l'.2
    exact ⟨x, Subtype.ext hy⟩
  obtain ⟨gm, h1, h2, h3, h4⟩ :=
    exists_saturated_embedding_of_restrict inc (monomialLattice V (pullback X π₀) η) (monomialLattice V (pullback X π₀) η') res hres hsur E w hE E' w' hE'
  refine ⟨gm, ?_, h2, h3, h4⟩
  intro m hm x
  have hm' : m ∈ monomials (pullback X π₀) η' := Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.MonomialPullback.mem_monomials_of_le hI hG hη hη' hle hm
  rw [monomialForm_of_mem_monomials E hm, monomialForm_of_mem_monomials E' hm', h1]
  rfl
end

end Desingularization.SemistableReduction.CellComplexes.StrataCells
