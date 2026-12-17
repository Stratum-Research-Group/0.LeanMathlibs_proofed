import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.TwistedUntiltPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

universe u

namespace TwistedMoveLift.TeichmullerTwist

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] {l : ℕ} (G : TorusGrading k K' l)

theorem eq_of_sum_eq_of_mem_piece {s : Finset (Fin l → ℤ)} {x y : (Fin l → ℤ) → K'} (hx : ∀ v, x v ∈ G.pc v)
    (hy : ∀ v, y v ∈ G.pc v) (h : ∑ v ∈ s, x v = ∑ v ∈ s, y v) : ∀ v ∈ s, x v = y v := by
  classical
  intro v hv
  have h0 : ∑ w ∈ s, (x w - y w) = 0 := by rw [Finset.sum_sub_distrib, h, sub_self]
  rw [← Finset.add_sum_erase _ _ hv] at h0
  have hm : x v - y v ∈ ⨆ (w) (_ : w ≠ v), G.pc w := by
    rw [eq_neg_of_add_eq_zero_left h0]
    refine neg_mem (Submodule.sum_mem _ fun w hw => ?_)
    exact Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hw)
      (Submodule.sub_mem _ (hx w) (hy w)))
  exact sub_eq_zero.1
    ((Submodule.disjoint_def.1 (G.indep v)) _ (Submodule.sub_mem _ (hx v) (hy v)) hm)

variable (A : Subalgebra k K')

def gradingPiece (v : Fin l → ℤ) : Submodule k A := (G.pc v).comap A.val.toLinearMap

theorem isInternal_gradingPiece (hA : G.IsHomogeneous A) : DirectSum.IsInternal (gradingPiece G A) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun v => ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    have h1 : (x : K') ∈ ⨆ (w) (_ : w ≠ v), G.pc w := by
      have := Submodule.mem_map_of_mem (f := A.val.toLinearMap) hx'
      simp only [Submodule.map_iSup] at this
      exact (iSup₂_mono fun w _ => Submodule.map_comap_le _ _) this
    exact Subtype.ext ((Submodule.disjoint_def.1 (G.indep v)) _ hx h1)
  · rw [eq_top_iff]
    rintro a -
    have ha : (a : K') ∈ ⨆ v, G.pc v ⊓ Subalgebra.toSubmodule A := hA a.2
    have key := Submodule.iSup_induction (fun v => G.pc v ⊓ Subalgebra.toSubmodule A)
      (motive := fun y => ∃ h : y ∈ A, (⟨y, h⟩ : A) ∈ ⨆ v, gradingPiece G A v) ha
      (fun v y hy => ⟨hy.2, Submodule.mem_iSup_of_mem v hy.1⟩)
      ⟨zero_mem _, Submodule.zero_mem _⟩
      (fun y₁ y₂ ⟨h₁, m₁⟩ ⟨h₂, m₂⟩ => ⟨add_mem h₁ h₂, Submodule.add_mem _ m₁ m₂⟩)
    obtain ⟨_, hm⟩ := key
    exact hm

noncomputable def gradedRing (hA : G.IsHomogeneous A) : GradedRing (gradingPiece G A) :=
  { toDecomposition := (isInternal_gradingPiece G A hA).chooseDecomposition
    one_mem := show ((1 : A) : K') ∈ G.pc 0 from G.one
    mul_mem := fun i j a b ha hb => show ((a * b : A) : K') ∈ G.pc (i + j) from G.mul i j _ _ ha hb }

end

section
variable {S T : Type u} [CommRing S] [CommRing T] {σ : Type u} [SetLike σ S] [AddSubgroupClass σ S] {l : ℕ}
variable (𝒜 : (Fin l → ℤ) → σ) [GradedRing 𝒜]

noncomputable def characterValue (c : Fin l → Tˣ) (v : Fin l → ℤ) : Tˣ := ∏ k, c k ^ v k

theorem characterValue_zero (c : Fin l → Tˣ) : characterValue c 0 = 1 := by simp [characterValue]

theorem characterValue_add (c : Fin l → Tˣ) (a b : Fin l → ℤ) : characterValue c (a + b) = characterValue c a * characterValue c b := by
  simp only [characterValue, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

noncomputable def twistedComponent (c : Fin l → Tˣ) (φ : S →+* T) (v : Fin l → ℤ) : 𝒜 v →+ T :=
  (AddMonoidHom.mulLeft (characterValue c v : T)).comp ((φ : S →+ T).comp (AddSubmonoidClass.subtype (𝒜 v)))

theorem twistedComponent_apply (c : Fin l → Tˣ) (φ : S →+* T) (v : Fin l → ℤ) (x : 𝒜 v) :
    twistedComponent 𝒜 c φ v x = (characterValue c v : T) * φ x := rfl

noncomputable def twistByCharacter (c : Fin l → Tˣ) (φ : S →+* T) : S →+* T :=
  (DirectSum.toSemiring (twistedComponent 𝒜 c φ)
      (by rw [twistedComponent_apply, SetLike.coe_gOne, characterValue_zero, map_one, Units.val_one, one_mul])
      (fun {a b} x y => by
        rw [twistedComponent_apply, twistedComponent_apply, twistedComponent_apply, SetLike.coe_gMul, characterValue_add, map_mul, Units.val_mul]
        ring)).comp
    (DirectSum.decomposeRingEquiv 𝒜).toRingHom

theorem twistByCharacter_of_mem (c : Fin l → Tˣ) (φ : S →+* T) {v : Fin l → ℤ} {s : S} (hs : s ∈ 𝒜 v) :
    twistByCharacter 𝒜 c φ s = (characterValue c v : T) * φ s := by
  have e : (DirectSum.decomposeRingEquiv 𝒜) s = DirectSum.decompose 𝒜 s := rfl
  simp only [twistByCharacter, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e]
  rw [DirectSum.decompose_of_mem 𝒜 hs, DirectSum.toSemiring_of, twistedComponent_apply]

end

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] {l : ℕ} (G : TorusGrading k K' l)
  (A : Subalgebra k K') (hA : G.IsHomogeneous A)

open Classical in
theorem coe_decompose_sum (a : A) :
    letI := gradedRing G A hA
    ∑ v ∈ (DirectSum.decompose (gradingPiece G A) a).support, ((DirectSum.decompose (gradingPiece G A) a v : A) : K') = a := by
  letI := gradedRing G A hA
  classical
  have := congrArg (fun z : A => (z : K')) (DirectSum.sum_support_decompose (gradingPiece G A) a)
  simpa [AddSubmonoidClass.coe_finsetSum] using this

theorem decompose_add_mul_of_mem_piece {u : Fin l → ℤ} {f : K'} (hf : f ∈ G.pc u) {a b : A} (h : f * (b : K') = a)
    (w : Fin l → ℤ) :
    letI := gradedRing G A hA
    f * ((DirectSum.decompose (gradingPiece G A) b w : A) : K') =
      ((DirectSum.decompose (gradingPiece G A) a (u + w) : A) : K') := by
  letI := gradedRing G A hA
  classical
  set da := DirectSum.decompose (gradingPiece G A) a with hda
  set db := DirectSum.decompose (gradingPiece G A) b with hdb
  set s := da.support ∪ db.support.image (fun w => u + w) with hs
  have hx : ∀ v, ((da v : A) : K') ∈ G.pc v := fun v => (da v).2
  have hy : ∀ v, f * ((db (v - u) : A) : K') ∈ G.pc v := fun v => by
    have := G.mul u (v - u) _ _ hf (db (v - u)).2
    rwa [add_sub_cancel] at this
  have hsa : ∑ v ∈ s, ((da v : A) : K') = a := by
    rw [← Finset.sum_subset Finset.subset_union_left (fun v _ hv => by
      rw [DFinsupp.notMem_support_iff.1 hv]; rfl)]
    exact coe_decompose_sum G A hA a
  have hsb : ∑ v ∈ s, f * ((db (v - u) : A) : K') = f * b := by
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_image (s := s) (g := fun v => v - u) (f := fun w => ((db w : A) : K'))
      (fun x _ y _ hxy => sub_left_injective hxy)]
    rw [← Finset.sum_subset (s₁ := db.support) (fun w hw => Finset.mem_image.2
        ⟨u + w, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw), by simp⟩)
      (fun v _ hv => by rw [DFinsupp.notMem_support_iff.1 hv]; rfl)]
    exact coe_decompose_sum G A hA b
  have key := eq_of_sum_eq_of_mem_piece G hx hy (by rw [hsa, hsb, h])
  by_cases hw : u + w ∈ s
  · have := key _ hw
    rw [add_sub_cancel_left] at this
    exact this.symm
  · have hb : w ∉ db.support := fun hw' =>
      hw (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw'))
    have ha : u + w ∉ da.support := fun h' => hw (Finset.mem_union_left _ h')
    rw [DFinsupp.notMem_support_iff.1 hb, DFinsupp.notMem_support_iff.1 ha]
    simp

end

end TwistedMoveLift.TeichmullerTwist

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
