import Foliation.AllRanks.Global.Assembly.StableAffineCoverOfChartLeaves

open AlgebraicGeometry CategoryTheory Limits Foliation.Statement CompleteModels Foliation.Compat.Regularity

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

theorem mem_support_iff_notMem_basicOpen {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) (s : Γ(X, U.1))
    (hs : I.ideal U = Ideal.span {s}) (z : X) (hz : z ∈ U.1) : z ∈ I.support ↔ z ∉ X.basicOpen s := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hz, hs, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff]
  simp

theorem boundaryPrimeCriterionOnChart : BoundaryPrimeCriterionOnChart.{u} := by
  intro R hR P k _ _ E _ _ D hD f hf _ hP _ V hV h s hs Q hQ
  haveI : Nonempty V := ⟨⟨_, h⟩⟩
  let g : Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V) →+* openSectionsSubalgebra R hR P k D hD f hf hP V h :=
    (principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V).codRestrict _ (fun a => (mem_openSectionsSubalgebra R hR P k D hD f hf hP V h _).2 ⟨a, rfl⟩)
  let q := Q.comap g
  haveI hq : q.IsPrime := Ideal.comap_isPrime _ _
  let z := hV.fromSpec (⟨q, hq⟩ : PrimeSpectrum Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V))
  have hz : z ∈ V := by
    have : z ∈ Set.range hV.fromSpec := ⟨_, rfl⟩
    rwa [hV.range_fromSpec] at this
  have hmemb : ∀ a : Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V),
      z ∈ (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.basicOpen a ↔ a ∉ q := by
    intro a
    show (⟨q, hq⟩ : PrimeSpectrum Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V)) ∈
      hV.fromSpec ⁻¹ᵁ (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.basicOpen a ↔ _
    rw [hV.fromSpec_preimage_basicOpen]
    rfl
  have hle : V ≤ (principalizedSpecToSpec R hR P k D hD f hf) ⁻¹ᵁ (⊤ : (Spec (.of D)).Opens) := fun _ _ => trivial
  set pf := ((principalizedSpecToSpec R hR P k D hD f hf).appLE ⊤ V hle).hom ((Scheme.ΓSpecIso (.of D)).inv f) with hpfdef
  have hpf : principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V pf = f := principalizedSpecSectionsEmbedding_appLE R hR P k D hD f hf hP V hle f
  have hf1 : (∃ a ∈ Q, (a : E) = (f : E)) ↔ pf ∈ q := by
    constructor
    · rintro ⟨a, ha, haf⟩
      show g pf ∈ Q
      have : g pf = a := Subtype.ext (hpf.trans haf.symm)
      rw [this]
      exact ha
    · intro h'
      exact ⟨g pf, h', hpf⟩
  have hf2 : pf ∈ q ↔ z ∈ ⋃ Dv ∈ (principalizationOfResolvedSpec R hR P k D hD f hf).divisors, (Dv.support : Set (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top) := by
    rw [← (principalizationOfResolvedSpec_good R hR P k D hD f hf hP).preimage_support_eq_iUnion, ← not_iff_not, ← hmemb, hpfdef, Scheme.basicOpen_appLE]
    simp only [Set.mem_preimage, TopologicalSpace.Opens.mem_inf, hz, true_and]
    rw [Scheme.IdealSheafData.support_comap]
    show _ ↔ ¬ ((specResolutionSeq R k D hD).topMap ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap z) ∈ (principalIdealSheaf k D f).support)
    rw [mem_support_iff_notMem_basicOpen (principalIdealSheaf k D f) ⟨⊤, isAffineOpen_top _⟩ ((Scheme.ΓSpecIso (.of D)).inv f)
      (Scheme.IdealSheafData.ofIdealTop_ideal_top _) _ trivial, not_not]
    rfl
  rw [hf1, hf2]
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨Dv, hDv, hzD⟩
    obtain ⟨l, rfl⟩ := List.mem_iff_get.1 hDv
    refine ⟨l, ?_⟩
    show g (s l) ∈ Q
    have := (mem_support_iff_notMem_basicOpen _ ⟨V, hV⟩ (s l) (hs l) z hz).1 hzD
    rw [hmemb, not_not] at this
    exact this
  · rintro ⟨l, hl⟩
    refine ⟨(principalizationOfResolvedSpec R hR P k D hD f hf).divisors.get l, List.mem_iff_get.2 ⟨l, rfl⟩, ?_⟩
    refine (mem_support_iff_notMem_basicOpen _ ⟨V, hV⟩ (s l) (hs l) z hz).2 ?_
    rw [hmemb, not_not]
    exact hl

end Foliation.AllRanks.Global.Assembly
