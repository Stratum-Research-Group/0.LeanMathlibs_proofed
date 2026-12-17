import Desingularization.SemistableReduction.GoodModels.GluedChartSchemes.SpecMapInclusion

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory Limits Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open scoped NNReal

noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
universe u
variable {k Ks : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field Ks] [Algebra k Ks]

structure Charts (vk : Valuation k ℝ≥0) (Ks : Type u) [Field Ks] [Algebra k Ks] where
  s : Set (Subalgebra vk.integer Ks)
  fin : s.Finite
  ne : s.Nonempty
  chart : ∀ A ∈ s, IsAffineChart A
  sep : ∀ R ∈ ⋃ A ∈ s, spec A, ∀ R' ∈ ⋃ A ∈ s, spec A, ∀ O : Subalgebra vk.integer Ks,
    (∀ x : Ks, x ∈ O ∨ x⁻¹ ∈ O) → Dominates O R → Dominates O R' → R = R'

variable (D : Charts vk Ks)

structure Idx where

  val : Finset (Subalgebra vk.integer Ks)
  ne : val.Nonempty
  sub : ↑val ⊆ D.s

instance : Preorder (Idx D) where
  le T T' := T'.1 ⊆ T.1
  le_refl T := Finset.Subset.refl _
  le_trans _ _ _ h h' := Finset.Subset.trans h' h

theorem subset_of_hom {D : Charts vk Ks} {T T' : Idx D} (f : T ⟶ T') : T'.1 ⊆ T.1 := leOfHom f

def cmp (T : Finset (Subalgebra vk.integer Ks)) : Subalgebra vk.integer Ks := ⨆ A ∈ T, A

theorem le_compositum {T : Finset (Subalgebra vk.integer Ks)} {A : Subalgebra vk.integer Ks} (hA : A ∈ T) : A ≤ cmp T :=
  le_iSup₂ (f := fun B (_ : B ∈ T) => B) A hA

theorem compositum_le {T : Finset (Subalgebra vk.integer Ks)} {R : Subalgebra vk.integer Ks} (h : ∀ A ∈ T, A ≤ R) :
    cmp T ≤ R :=
  iSup₂_le h

theorem compositum_mono {T T' : Finset (Subalgebra vk.integer Ks)} (h : T' ⊆ T) : cmp T' ≤ cmp T :=
  compositum_le fun _ hA => le_compositum (h hA)

theorem compositum_fg {T : Finset (Subalgebra vk.integer Ks)} (hT : ∀ A ∈ T, A.FG) : (cmp T).FG := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have : cmp (∅ : Finset (Subalgebra vk.integer Ks)) = ⊥ := by simp [cmp]
    rw [this]; exact Subalgebra.fg_bot
  | insert a T ha ih =>
    have : cmp (insert a T) = a ⊔ cmp T := Finset.iSup_insert a T (fun A => A)
    rw [this]
    exact (hT a (Finset.mem_insert_self a T)).sup (ih fun A hA => hT A (Finset.mem_insert_of_mem hA))

variable {D} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem spec_subset_iUnion_spec (T : Idx D) : ∀ A ∈ T.1, spec A ⊆ ⋃ A ∈ D.s, spec A := fun _ hA =>
  Set.subset_biUnion_of_mem (u := fun A => spec A) (T.sub hA)

theorem localizationAt_compositum_mem_spec (T : Idx D) {q : Ideal (cmp T.1)} (hq : q.IsPrime) {A : Subalgebra vk.integer Ks}
    (hA : A ∈ T.1) : localizationAt (cmp T.1) q ∈ spec A :=
  localizationAt_iSup_mem_spec D.sep (spec_subset_iUnion_spec T) hq hA

theorem localizationAt_compositum_mem_spec_compositum_of_subset (T : Idx D) {q : Ideal (cmp T.1)} (hq : q.IsPrime) {T' : Finset (Subalgebra vk.integer Ks)}
    (hT' : T'.Nonempty) (h : T' ⊆ T.1) : localizationAt (cmp T.1) q ∈ spec (cmp T') := by
  obtain ⟨A, hA⟩ := hT'
  exact mem_spec_of_le_of_le (localizationAt_compositum_mem_spec T hq (h hA)) (le_compositum hA) ((compositum_mono h).trans (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts.le_localizationAt _ q))

theorem localizationAt_compositum_comap_eq {T T' : Idx D} (h : T'.1 ⊆ T.1) {q : Ideal (cmp T.1)} (hq : q.IsPrime) :
    localizationAt (cmp T'.1) (q.comap (Subalgebra.inclusion (compositum_mono h))) = localizationAt (cmp T.1) q :=
  localizationAt_comap_eq_of_mem_spec (compositum_mono h) hq (localizationAt_compositum_mem_spec_compositum_of_subset T hq T'.ne h)

variable (D)

noncomputable def dgm : Idx D ⥤ Scheme.{u} where
  obj T := Spec (CommRingCat.of (cmp T.1))
  map f := specMap (compositum_mono (subset_of_hom f))
  map_id _ := specMap_refl _
  map_comp f g := specMap_trans (compositum_mono (subset_of_hom g)) (compositum_mono (subset_of_hom f))

instance (T T' : Idx D) (f : T ⟶ T') : IsOpenImmersion ((dgm D).map f) :=
  isOpenImmersion_specMap_of_fg _ (compositum_fg fun A hA => (D.chart A (T.sub hA)).1) fun _ hq =>
    (localizationAt_compositum_comap_eq (subset_of_hom f) hq).symm.le

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
end

noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
universe u
variable {k Ks : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field Ks] [Algebra k Ks] {D : Charts vk Ks} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

open Classical in

def Idx.union (T T' : Idx D) : Idx D :=
  ⟨T.1 ∪ T'.1, T.ne.mono Finset.subset_union_left, by rw [Finset.coe_union]; exact Set.union_subset T.sub T'.sub⟩

open Classical in
theorem Idx.subset_union_left (T T' : Idx D) : T.1 ⊆ (Idx.union T T').1 := Finset.subset_union_left

open Classical in
theorem Idx.subset_union_right (T T' : Idx D) : T'.1 ⊆ (Idx.union T T').1 := Finset.subset_union_right

open Classical in
theorem Idx.mem_or_mem_of_mem_union {T T' : Idx D} {A : Subalgebra vk.integer Ks} (h : A ∈ (Idx.union T T').1) :
    A ∈ T.1 ∨ A ∈ T'.1 :=
  Finset.mem_union.1 h

theorem localizationAt_compositum_mem_spec_compositum (T : Idx D) {q : Ideal (cmp T.1)} (hq : q.IsPrime) :
    localizationAt (cmp T.1) q ∈ spec (cmp T.1) :=
  localizationAt_compositum_mem_spec_compositum_of_subset T hq T.ne (Finset.Subset.refl _)

theorem exists_localizationAt_compositum_eq (T : Idx D) {R : Subalgebra vk.integer Ks} {A : Subalgebra vk.integer Ks} (hA : A ∈ T.1)
    (hR : R ∈ spec A) (hTR : cmp T.1 ≤ R) : ∃ x : PrimeSpectrum (cmp T.1), localizationAt (cmp T.1) x.asIdeal = R := by
  have hs : R ∈ spec (cmp T.1) := mem_spec_of_le_of_le hR (le_compositum hA) hTR
  obtain ⟨hL, hLo⟩ := mem_spec_iff.1 hs
  exact ⟨⟨_, comapMaximalIdeal_isPrime hLo.1 hL⟩, (eq_localizationAt_comapMaximalIdeal hL hLo).symm⟩

instance : (dgm D ⋙ Scheme.forget).IsLocallyDirected := by
  constructor
  intro i j k fi fj xi xj e
  change PrimeSpectrum (cmp i.1) at xi
  change PrimeSpectrum (cmp j.1) at xj
  have e' : xi.asIdeal.comap (Subalgebra.inclusion (compositum_mono (subset_of_hom fi))) =
      xj.asIdeal.comap (Subalgebra.inclusion (compositum_mono (subset_of_hom fj))) :=
    congrArg PrimeSpectrum.asIdeal e
  have hij : localizationAt (cmp i.1) xi.asIdeal = localizationAt (cmp j.1) xj.asIdeal := by
    rw [← localizationAt_compositum_comap_eq (subset_of_hom fi) xi.isPrime, ← localizationAt_compositum_comap_eq (subset_of_hom fj) xj.isPrime, e']
  let l := Idx.union i j
  obtain ⟨A, hA⟩ := i.ne
  have hle : cmp l.1 ≤ localizationAt (cmp i.1) xi.asIdeal := compositum_le fun B hB => by
    rcases Idx.mem_or_mem_of_mem_union hB with hB | hB
    · exact (le_compositum hB).trans (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts.le_localizationAt _ _)
    · rw [hij]; exact (le_compositum hB).trans (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts.le_localizationAt _ _)
  obtain ⟨x, hx⟩ := exists_localizationAt_compositum_eq l (Idx.subset_union_left i j hA) (localizationAt_compositum_mem_spec i xi.isPrime hA) hle
  have key : ∀ (T : Idx D) (h : T.1 ⊆ l.1) (y : PrimeSpectrum (cmp T.1)),
      localizationAt (cmp T.1) y.asIdeal = localizationAt (cmp l.1) x.asIdeal →
      specMap (compositum_mono h) x = y := fun T h y hy => by
    refine PrimeSpectrum.ext (eq_of_localizationAt_eq (Ideal.comap_isPrime _ _) y.isPrime ?_)
    show localizationAt (cmp T.1) (x.asIdeal.comap (Subalgebra.inclusion (compositum_mono h))) = _
    rw [localizationAt_compositum_comap_eq h x.isPrime, hy]
  refine ⟨l, homOfLE (Idx.subset_union_left i j), homOfLE (Idx.subset_union_right i j), x, key i (Idx.subset_union_left i j) xi hx.symm, key j (Idx.subset_union_right i j) xj ?_⟩
  rw [hx, hij]

abbrev gluedScheme (D : Charts vk Ks) : Scheme.{u} := colimit (dgm D)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
end
