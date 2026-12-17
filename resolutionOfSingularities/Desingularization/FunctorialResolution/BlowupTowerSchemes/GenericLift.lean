import Desingularization.FunctorialResolution.BlowupTowerSchemes.IntegralClosureFiniteness
import Desingularization.FunctorialResolution.IntegralClosurePowers.BlowupChartData.BlowupChartData
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplementExtra
open AlgebraicGeometry CategoryTheory Desingularization.Blowup

universe u

namespace Desingularization.FunctorialResolution.BlowupTowerSchemes

variable {A : Type u} [CommRing A]

theorem preimage_basicOpen_eq_top {S : Scheme.{u}} (η : Spec (CommRingCat.of (FractionRing A)) ⟶ S) (U : S.Opens)
    (hpre : η ⁻¹ᵁ U = ⊤) (s : Γ(S, U)) (hs : IsUnit (genericSection η U hpre s)) : η ⁻¹ᵁ S.basicOpen s = ⊤ := by
  rw [Scheme.Hom.preimage_basicOpen]
  have hu : IsUnit ((η.appLE U ⊤ hpre.ge).hom s) := by
    have := hs.map (Scheme.ΓSpecIso (CommRingCat.of (FractionRing A))).inv.hom
    simpa [genericSection] using this
  have h2 := Scheme.basicOpen_of_isUnit _ hu
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res] at h2
  simpa using h2

theorem exists_generic_lift_to_blowup {S B : Scheme.{u}} {b : B ⟶ S} {I : S.IdealSheafData} (hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf b I) {ι : Type u}
    (D : FractionFieldAffineCover A S ι) (n : ι → ℕ) (G : ∀ i, Fin (n i) → FractionRing A)
    (hGn : ∀ i l, G i l ∈ nonZeroDivisors (FractionRing A)) (hG : ∀ i l, G i l ∈ D.ring i)
    (hI : ∀ i, I.ideal (D.chartOpen i) = Ideal.span (genericSection D.genericPoint (D.chartOpen i) (D.preimage_chartOpen i) ⁻¹' Set.range (G i)))
    (hn : ∀ i, 0 < n i) :
    ∃ ηB : Spec (CommRingCat.of (FractionRing A)) ⟶ B, ηB ≫ b = D.genericPoint := by
  have hcomap : I.comap D.genericPoint = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap, eq_bot_iff]
    intro t ht
    have hmem : D.genericPoint.base t ∈ ⨆ i, (D.chartOpen i : S.Opens) := by
      rw [D.iSup_chartOpen]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hmem
    obtain ⟨y, hy⟩ := (D.mem_ring_iff i _).mp (hG i ⟨0, hn i⟩)
    have hyI : y ∈ I.ideal (D.chartOpen i) := by
      rw [hI i]
      exact Ideal.subset_span ⟨⟨0, hn i⟩, hy.symm⟩
    have htop := preimage_basicOpen_eq_top D.genericPoint (D.chartOpen i) (D.preimage_chartOpen i) y
      (by rw [hy]; exact isUnit_of_mem_nonZeroDivisors_fraction (hGn i ⟨0, hn i⟩))
    have hb' : D.genericPoint.base t ∈ S.basicOpen y := by
      have : t ∈ D.genericPoint ⁻¹ᵁ S.basicOpen y := by rw [htop]; trivial
      exact this
    have hs : D.genericPoint.base t ∈ I.support := ht
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := D.chartOpen i) hi, Scheme.mem_zeroLocus_iff] at hs
    exact (hs y hyI hb').elim
  exact hb.exists_lift D.genericPoint (by rw [hcomap]; exact isLocallyGeneratedByNonZeroDivisor_top _)

theorem blowup_charts_of_generic_lift {S B : Scheme.{u}} {b : B ⟶ S} {I : S.IdealSheafData} (hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf b I)
    (η : Spec (CommRingCat.of (FractionRing A)) ⟶ S) (ηB : Spec (CommRingCat.of (FractionRing A)) ⟶ B)
    (hηB : ηB ≫ b = η) (U : S.affineOpens) (hpre : η ⁻¹ᵁ (U : S.Opens) = ⊤) (R : Subalgebra A (FractionRing A))
    (hinj : Function.Injective (genericSection η U hpre)) (hrange : ∀ x, x ∈ R ↔ ∃ y, genericSection η U hpre y = x)
    {n : ℕ} (G : Fin n → FractionRing A) (hG : ∀ l, G l ∈ R) (hGn : ∀ l, G l ∈ nonZeroDivisors (FractionRing A))
    (hI : I.ideal U = Ideal.span (genericSection η U hpre ⁻¹' Set.range G)) :
    ∃ V : Fin n → B.Opens, (∀ l, IsAffineOpen (V l)) ∧ (∀ l, V l ≤ b ⁻¹ᵁ (U : S.Opens)) ∧
      (b ⁻¹ᵁ (U : S.Opens) ≤ ⨆ l, V l) ∧ (∀ l, ηB ⁻¹ᵁ V l = ⊤) ∧
      ∀ l (h : ηB ⁻¹ᵁ V l = ⊤), Function.Injective (genericSection ηB (V l) h) ∧
        ∀ x, x ∈ Algebra.adjoin A ((R : Set (FractionRing A)) ∪
          (fun y => y * Ring.inverse (G l)) '' Set.range G) ↔ ∃ y, genericSection ηB (V l) h y = x := by
  classical
  obtain ⟨C⟩ := Desingularization.FunctorialResolution.IntegralClosurePowers.nonempty_blowupChartData hb U
  have hex : ∀ l, ∃ y, genericSection η U hpre y = G l := fun l => (hrange _).mp (hG l)
  choose g hg using hex
  have hgI : ∀ l, g l ∈ I.ideal U := fun l => by
    rw [hI]
    exact Ideal.subset_span ⟨l, (hg l).symm⟩
  have hunit : ∀ l, IsUnit (G l) := fun l => isUnit_of_mem_nonZeroDivisors_fraction (hGn l)
  have hbasic : ∀ l, ηB ⁻¹ᵁ B.basicOpen (b.app U (g l)) = ⊤ := by
    intro l
    rw [← Scheme.Hom.preimage_basicOpen, ← Scheme.Hom.comp_preimage, hηB]
    exact preimage_basicOpen_eq_top η U hpre (g l) (by rw [hg l]; exact hunit l)
  have hVtop : ∀ l, ηB ⁻¹ᵁ C.chartOpen (g l) = ⊤ := by
    intro l
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ ηB ⁻¹ᵁ B.basicOpen (b.app U (g l)) := by rw [hbasic l]; trivial
    exact C.basicOpen_le_chartOpen _ (hgI l) hx
  refine ⟨fun l => C.chartOpen (g l), fun l => C.isAffineOpen_chartOpen _ (hgI l),
    fun l => C.chartOpen_le _, ?_, hVtop, ?_⟩
  · intro x hx
    obtain ⟨a, ⟨m, hm⟩, hxa⟩ := C.exists_mem_chartOpen _ hI.symm x hx
    have ha : a = g m := hinj (hm.symm.trans (hg m).symm)
    subst ha
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨m, hxa⟩
  · intro l h
    have hφc : ∀ x, genericSection ηB (C.chartOpen (g l)) h
        ((b.appLE U (C.chartOpen (g l)) (C.chartOpen_le (g l))).hom x) = genericSection η U hpre x :=
      fun x => genericSection_comp b η ηB hηB U _ (C.chartOpen_le _) hpre h x
    have hnzd := C.appLE_mem_nonZeroDivisors _ (hgI l)
    have hR : ∀ x, genericSection η U hpre x ∈ Algebra.adjoin A ((R : Set (FractionRing A)) ∪
        (fun y => y * Ring.inverse (G l)) '' Set.range G) :=
      fun x => Algebra.subset_adjoin (Or.inl ((hrange _).mpr ⟨x, rfl⟩))
    have h1 : ∀ s ∈ I.ideal U, genericSection η U hpre s * Ring.inverse (G l) ∈
        Algebra.adjoin A ((R : Set (FractionRing A)) ∪ (fun y => y * Ring.inverse (G l)) '' Set.range G) := by
      intro s hs
      rw [hI] at hs
      induction hs using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨m, hm⟩ := hz
        rw [← hm]
        exact Algebra.subset_adjoin (Or.inr ⟨G m, ⟨m, rfl⟩, rfl⟩)
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add, add_mul]
        exact Subalgebra.add_mem _ hx hy
      | smul a x _ hx =>
        rw [smul_eq_mul, map_mul, mul_assoc]
        exact Subalgebra.mul_mem _ (hR a) hx
    have key : ∀ n : ℕ, ∀ r ∈ I.ideal U ^ n, genericSection η U hpre r * Ring.inverse (G l) ^ n ∈
        Algebra.adjoin A ((R : Set (FractionRing A)) ∪ (fun y => y * Ring.inverse (G l)) '' Set.range G) := by
      intro n
      induction n with
      | zero => intro r _; simpa using hR r
      | succ n ih =>
        intro r hr
        rw [pow_succ] at hr
        refine Submodule.mul_induction_on hr ?_ ?_
        · intro a ha s hs
          have e : genericSection η U hpre (a * s) * Ring.inverse (G l) ^ (n + 1) =
              (genericSection η U hpre a * Ring.inverse (G l) ^ n) *
                (genericSection η U hpre s * Ring.inverse (G l)) := by
            rw [map_mul, pow_succ]; ring
          rw [e]
          exact Subalgebra.mul_mem _ (ih a ha) (h1 s hs)
        · intro x y hx hy
          rw [map_add, add_mul]
          exact Subalgebra.add_mem _ hx hy
    constructor
    · rw [injective_iff_map_eq_zero]
      intro y hy
      obtain ⟨n, r, -, hry⟩ := C.exists_pow_mul_eq _ (hgI l) y
      have hψ : genericSection η U hpre r = 0 := by
        rw [← hφc, ← hry, map_mul, hy, mul_zero]
      have hr0 : r = 0 := hinj (by rw [hψ, map_zero])
      rw [hr0, map_zero] at hry
      exact (mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem hnzd n)).mp hry
    · intro x
      constructor
      · intro hx
        induction hx using Algebra.adjoin_induction with
        | mem x hx =>
          rcases hx with hxR | ⟨_, ⟨m, rfl⟩, rfl⟩
          · obtain ⟨y, rfl⟩ := (hrange x).mp hxR
            exact ⟨_, hφc y⟩
          · obtain ⟨t, ht⟩ := C.appLE_dvd _ (hgI l) _ (hgI m)
            refine ⟨t, ?_⟩
            have e := congrArg (genericSection ηB (C.chartOpen (g l)) h) ht
            rw [map_mul, hφc, hφc, hg, hg] at e
            show _ = G m * Ring.inverse (G l)
            rw [← e, mul_comm (G l), mul_assoc, Ring.mul_inverse_cancel _ (hunit l), mul_one]
        | algebraMap a =>
          obtain ⟨y, hy⟩ := (hrange _).mp (R.algebraMap_mem a)
          exact ⟨_, (hφc y).trans hy⟩
        | add x y _ _ hx hy =>
          obtain ⟨u, rfl⟩ := hx
          obtain ⟨v, rfl⟩ := hy
          exact ⟨u + v, map_add _ _ _⟩
        | mul x y _ _ hx hy =>
          obtain ⟨u, rfl⟩ := hx
          obtain ⟨v, rfl⟩ := hy
          exact ⟨u * v, map_mul _ _ _⟩
      · rintro ⟨y, rfl⟩
        obtain ⟨n, r, hr, hry⟩ := C.exists_pow_mul_eq _ (hgI l) y
        have e := congrArg (genericSection ηB (C.chartOpen (g l)) h) hry
        rw [map_mul, map_pow, hφc, hφc, hg] at e
        have e2 : genericSection ηB (C.chartOpen (g l)) h y =
            genericSection η U hpre r * Ring.inverse (G l) ^ n := by
          rw [← e, mul_comm (G l ^ n), mul_assoc, ← mul_pow, Ring.mul_inverse_cancel _ (hunit l),
            one_pow, mul_one]
        rw [e2]
        exact key n r hr

end Desingularization.FunctorialResolution.BlowupTowerSchemes
