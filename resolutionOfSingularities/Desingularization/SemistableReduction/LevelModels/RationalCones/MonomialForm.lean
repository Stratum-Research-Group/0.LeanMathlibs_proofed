import Desingularization.SemistableReduction.LevelModels.RationalCones.FaceGenerators
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

open Classical in
noncomputable def monomialForm {V : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} {η : Subalgebra k K} {r : ℕ}
    (E : monomialLattice V π η ≃+ ((Fin r → ℤ) →+ ℤ)) (m : K) : (Fin r → ℤ) →+ ℤ :=
  if h : m ∈ Desingularization.LogRegularModels.monomials π η then E ⟨tropicalization V π η m, tropicalization_mem_monomialLattice h⟩ else 0

theorem monomialForm_eq_of_mem_monomials {V : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} {η : Subalgebra k K} {r : ℕ}
    (E : monomialLattice V π η ≃+ ((Fin r → ℤ) →+ ℤ)) {m : K} (h : m ∈ Desingularization.LogRegularModels.monomials π η) :
    monomialForm E m = E ⟨tropicalization V π η m, tropicalization_mem_monomialLattice h⟩ := by
  classical
  unfold monomialForm; rw [dif_pos h]

theorem monomialForm_spec_of_isGoodModelOver (hT : LocalToricStructure k) (hI : CoherentIdealProperties k) {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} {V : Desingularization.LogRegularModels.Model k K}
    (hG : IsGoodModelOver X π₀ V) {η : Subalgebra k K} (hη : η ∈ V) {r : ℕ}
    (E : monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) η ≃+ ((Fin r → ℤ) →+ ℤ)) (w : components V (Desingularization.LogRegularModels.pullback X π₀) η → Fin r → ℤ)
    (hE : ∀ (l : monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) η) ξ, E l (w ξ) = (l : components V (Desingularization.LogRegularModels.pullback X π₀) η → ℤ) ξ) :
    (∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η, ∀ ξ, monomialForm E m (w ξ) = ord (Desingularization.LogRegularModels.pullback X π₀) ξ.1 m) ∧
      (∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η, ∀ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η,
        monomialForm E (m * m') = monomialForm E m + monomialForm E m' ∧ (monomialForm E m = monomialForm E m' ↔ Desingularization.LogRegularModels.IsUnitIn η (m / m'))) ∧
      (∀ φ, ∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η, ∃ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η, φ = monomialForm E m - monomialForm E m') ∧
      (∀ φ, (∀ ξ, 0 ≤ φ (w ξ)) ↔ ∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η, monomialForm E m = φ) := by
  classical
  have hev : ∀ m (h : m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η), monomialForm E m = E ⟨tropicalization V (Desingularization.LogRegularModels.pullback X π₀) η m, tropicalization_mem_monomialLattice h⟩ := fun m h => monomialForm_eq_of_mem_monomials E h
  have hmξ : ∀ {m : K} (ξ : components V (Desingularization.LogRegularModels.pullback X π₀) η), m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η → m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) ξ.1 :=
    fun ξ hm => OrderLattices.mem_mono_of_le hI hG hη ξ.2.1 ξ.2.2.1 hm
  have hpt : ∀ ξ : components V (Desingularization.LogRegularModels.pullback X π₀) η, IsPoint ξ.1 := fun ξ => OrderLattices.isPoint_of_mem hG.2.2.1 ξ.2.1
  have h1 : (1 : K) ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η := OrderLattices.one_mem_mono hI hG hη
  have tmul : ∀ {m m' : K}, m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η → m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η →
      tropicalization V (Desingularization.LogRegularModels.pullback X π₀) η (m * m') = tropicalization V (Desingularization.LogRegularModels.pullback X π₀) η m + tropicalization V (Desingularization.LogRegularModels.pullback X π₀) η m' := by
    intro m m' hm hm'; funext ξ
    exact OrderLattices.ord_mul hT (hpt ξ) ξ.2.2.2 (hmξ ξ hm) (hmξ ξ hm')
  have tdiv : ∀ {m m' : K}, m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η → m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η →
      tropicalization V (Desingularization.LogRegularModels.pullback X π₀) η (m / m') = tropicalization V (Desingularization.LogRegularModels.pullback X π₀) η m - tropicalization V (Desingularization.LogRegularModels.pullback X π₀) η m' := by
    intro m m' hm hm'; funext ξ
    exact OrderLattices.ord_div hT (hpt ξ) ξ.2.2.2 (hmξ ξ hm) (hmξ ξ hm')
  have tone : tropicalization V (Desingularization.LogRegularModels.pullback X π₀) η 1 = 0 := by
    funext ξ; exact OrderLattices.ord_one hT (hpt ξ) ξ.2.2.2 (hmξ ξ h1)
  have hdiv : ∀ {m m' : K}, m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η → m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η →
      (m / m' ∈ η ↔ ∀ ξ : components V (Desingularization.LogRegularModels.pullback X π₀) η, tropicalization V (Desingularization.LogRegularModels.pullback X π₀) η m' ξ ≤ tropicalization V (Desingularization.LogRegularModels.pullback X π₀) η m ξ) := by
    intro m m' hm hm'
    rw [hT.div K X π₀ V hG η hη m' hm' m hm]
    exact ⟨fun h ξ => h ξ.1 ξ.2, fun h ξ hξ => h ⟨ξ, hξ⟩⟩
  have hEsub : ∀ {m m' : K} (hm : m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η) (hm' : m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η), monomialForm E m - monomialForm E m' =
      E ⟨tropicalization V (Desingularization.LogRegularModels.pullback X π₀) η m - tropicalization V (Desingularization.LogRegularModels.pullback X π₀) η m', sub_mem (tropicalization_mem_monomialLattice hm) (tropicalization_mem_monomialLattice hm')⟩ := by
    intro m m' hm hm'
    rw [hev m hm, hev m' hm', ← map_sub]; rfl
  have hsp : ∀ l ∈ monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) η, ∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η, ∃ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η, l = tropicalization V (Desingularization.LogRegularModels.pullback X π₀) η m - tropicalization V (Desingularization.LogRegularModels.pullback X π₀) η m' := by
    intro l hl
    induction hl using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      exact ⟨m, hm, 1, h1, by rw [tone, sub_zero]⟩
    | zero => exact ⟨1, h1, 1, h1, by rw [sub_self]⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := ihx
      obtain ⟨c, hc, d, hd, rfl⟩ := ihy
      exact ⟨a * c, OrderLattices.mul_mem_mono ha hc, b * d, OrderLattices.mul_mem_mono hb hd, by rw [tmul ha hc, tmul hb hd]; abel⟩
    | neg x _ ih =>
      obtain ⟨a, ha, b, hb, rfl⟩ := ih
      exact ⟨b, hb, a, ha, by abel⟩
  have hform : ∀ φ : (Fin r → ℤ) →+ ℤ, ∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η, ∃ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η, φ = monomialForm E m - monomialForm E m' := by
    intro φ
    obtain ⟨m, hm, m', hm', hl⟩ := hsp _ (E.symm φ).2
    refine ⟨m, hm, m', hm', ?_⟩
    rw [hEsub hm hm']
    apply E.symm.injective
    rw [AddEquiv.symm_apply_apply]
    exact Subtype.ext hl
  refine ⟨?_, ?_, hform, ?_⟩
  · intro m hm ξ
    rw [hev m hm, hE]; rfl
  · intro m hm m' hm'
    refine ⟨?_, ?_⟩
    · rw [hev _ (OrderLattices.mul_mem_mono hm hm'), hev m hm, hev m' hm', ← map_add]
      congr 1; exact Subtype.ext (tmul hm hm')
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
        funext ξ; exact le_antisymm (b2 ξ) (b1 ξ)
  · intro φ
    constructor
    · intro hφ
      obtain ⟨m, hm, m', hm', hφe⟩ := hform φ
      have hd : m / m' ∈ η := by
        refine (hdiv hm hm').2 fun ξ => ?_
        have := hφ ξ
        rw [hφe, AddMonoidHom.sub_apply, hev m hm, hev m' hm', hE, hE] at this
        exact sub_nonneg.1 this
      refine ⟨m / m', OrderLattices.div_mem_monomials_of_mem hm hm' hd, ?_⟩
      rw [hev _ (OrderLattices.div_mem_monomials_of_mem hm hm' hd), hφe, hEsub hm hm']
      congr 1; exact Subtype.ext (tdiv hm hm')
    · rintro ⟨m, hm, rfl⟩ ξ
      rw [hev m hm, hE]
      exact OrderLattices.ord_nonneg hT (hpt ξ) ξ.2.2.2 (hmξ ξ hm)

theorem exists_injective_monomialForm_comparison_of_le (hT : LocalToricStructure k) (hI : CoherentIdealProperties k) {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} {V : Desingularization.LogRegularModels.Model k K}
    (hG : IsGoodModelOver X π₀ V) {η η' : Subalgebra k K} (hη : η ∈ V) (hη' : η' ∈ V) (hle : η ≤ η') {r r' : ℕ}
    (E : monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) η ≃+ ((Fin r → ℤ) →+ ℤ)) (w : components V (Desingularization.LogRegularModels.pullback X π₀) η → Fin r → ℤ)
    (hE : ∀ (l : monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) η) ξ, E l (w ξ) = (l : components V (Desingularization.LogRegularModels.pullback X π₀) η → ℤ) ξ)
    (E' : monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) η' ≃+ ((Fin r' → ℤ) →+ ℤ)) (w' : components V (Desingularization.LogRegularModels.pullback X π₀) η' → Fin r' → ℤ)
    (hE' : ∀ (l : monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) η') ξ, E' l (w' ξ) = (l : components V (Desingularization.LogRegularModels.pullback X π₀) η' → ℤ) ξ) :
    ∃ gm : (Fin r' → ℤ) →+ (Fin r → ℤ),
      (∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η, ∀ x, monomialForm E m (gm x) = monomialForm E' m x) ∧ Function.Injective gm ∧
      (∀ (x : Fin r → ℤ) (a : ℤ), a ≠ 0 → (∃ y, gm y = a • x) → ∃ y, gm y = x) ∧
      ∀ ξ : components V (Desingularization.LogRegularModels.pullback X π₀) η', gm (w' ξ) = w ⟨ξ.1, ξ.2.1, le_trans hle ξ.2.2.1, ξ.2.2.2⟩ := by
  classical
  have : Finite (components V (Desingularization.LogRegularModels.pullback X π₀) η) := (hT.fin K X π₀ V hG η hη).to_subtype
  have : Finite (components V (Desingularization.LogRegularModels.pullback X π₀) η') := (hT.fin K X π₀ V hG η' hη').to_subtype
  let inc : components V (Desingularization.LogRegularModels.pullback X π₀) η' → components V (Desingularization.LogRegularModels.pullback X π₀) η := fun ξ => ⟨ξ.1, ξ.2.1, le_trans hle ξ.2.2.1, ξ.2.2.2⟩
  let pre : (components V (Desingularization.LogRegularModels.pullback X π₀) η → ℤ) →+ (components V (Desingularization.LogRegularModels.pullback X π₀) η' → ℤ) :=
    { toFun := fun f => f ∘ inc, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hpre : monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) η ≤ (monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) η').comap pre := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨m, hm, rfl⟩
    exact tropicalization_mem_monomialLattice (OrderLattices.mem_mono_of_le hI hG hη hη' hle hm)
  let res : monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) η →+ monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) η' := (pre.comp (monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) η).subtype).codRestrict (monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) η') (fun l => hpre l.2)
  have hres : ∀ (l : monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) η) ξ, (res l : components V (Desingularization.LogRegularModels.pullback X π₀) η' → ℤ) ξ = (l : components V (Desingularization.LogRegularModels.pullback X π₀) η → ℤ) (inc ξ) :=
    fun _ _ => rfl
  have hsur : Function.Surjective res := by
    have hle' : monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) η' ≤ (res.range).map (monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) η').subtype := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ⟨m', hm', rfl⟩
      obtain ⟨m, hm, hu⟩ := (hT.gen K X π₀ V hG η hη η' hη' hle).2 m' hm'
      refine ⟨⟨tropicalization V (Desingularization.LogRegularModels.pullback X π₀) η' m, tropicalization_mem_monomialLattice (OrderLattices.mem_mono_of_le hI hG hη hη' hle hm)⟩,
        ⟨⟨tropicalization V (Desingularization.LogRegularModels.pullback X π₀) η m, tropicalization_mem_monomialLattice hm⟩, rfl⟩, ?_⟩
      show tropicalization V (Desingularization.LogRegularModels.pullback X π₀) η' m = tropicalization V (Desingularization.LogRegularModels.pullback X π₀) η' m'
      funext ξ
      have hu' : Desingularization.LogRegularModels.IsUnitIn ξ.1 (m' / m) := OrderLattices.isUnitIn_of_le ξ.2.2.1 hu
      exact (OrderLattices.ord_eq_of_isUnit_div hT (OrderLattices.isPoint_of_mem hG.2.2.1 ξ.2.1) ξ.2.2.2 hm.2.1 hu').symm
    intro l'
    obtain ⟨y, ⟨x, rfl⟩, hy⟩ := hle' l'.2
    exact ⟨x, Subtype.ext hy⟩
  obtain ⟨gm, h1, h2, h3, h4⟩ := exists_saturated_embedding_of_restrict inc (monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) η) (monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) η') res hres hsur E w hE E' w' hE'
  refine ⟨gm, ?_, h2, h3, h4⟩
  intro m hm x
  have hm' : m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η' := OrderLattices.mem_mono_of_le hI hG hη hη' hle hm
  rw [monomialForm_eq_of_mem_monomials E hm, monomialForm_eq_of_mem_monomials E' hm', h1]
  rfl
end

end Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
