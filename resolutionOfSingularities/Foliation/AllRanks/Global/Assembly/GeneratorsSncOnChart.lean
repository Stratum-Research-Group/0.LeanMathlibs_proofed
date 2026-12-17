import Foliation.AllRanks.Global.Assembly.StableAffineCoverOfChartLeaves
import Foliation.AllRanks.Global.Assembly.SncOfLocalGenerators

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels Foliation.Compat.Regularity

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

theorem generatorsSncOnChart : GeneratorsSncOnChart.{u} := by
  intro R hR P k _ _ E _ _ D hD f hf _ hP _ V hV h s hs p hp
  haveI : Nonempty V := ⟨⟨_, h⟩⟩
  let φ : Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V) →+* openSectionsSubalgebra R hR P k D hD f hf hP V h :=
    (principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V).codRestrict (openSectionsSubalgebra R hR P k D hD f hf hP V h)
      (fun a => (mem_openSectionsSubalgebra R hR P k D hD f hf hP V h _).2 ⟨a, rfl⟩)
  have hinj : Function.Injective φ := fun a b hab =>
    principalizedSpecSectionsEmbedding_injective R hR P k D hD f hf hP V (congrArg Subtype.val hab)
  have hsurj : Function.Surjective φ := by
    intro z
    obtain ⟨a, ha⟩ := (mem_openSectionsSubalgebra R hR P k D hD f hf hP V h z.1).1 z.2
    exact ⟨a, Subtype.ext ha⟩
  let e := RingEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have hxv : ∀ l, sectionGenerator R hR P k D hD f hf hP V h s l = e (s l) := fun l => Subtype.ext rfl
  have key := isSncAt_sections_of_sncPosition
    ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap ≫ ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D))
    (principalizationOfResolvedSpec R hR P k D hD f hf).divisors (principalizationOfResolvedSpec_good R hR P k D hD f hf hP).snc.2 V hV s hs (p.comap e)
  intro c hc hsum j
  have hc' : ∀ i, e (e.symm (c i)) = c i := fun i => e.apply_symm_apply (c i)
  have h1 := key (fun i => e.symm (c i)) (fun i hi => by
      have := hc i (by rw [hxv]; exact hi)
      rw [this, map_zero]) (by
      have hm : e.symm (∑ i, c i * sectionGenerator R hR P k D hD f hf hP V h s i) ∈ (p ^ 2).map e.symm :=
        Ideal.mem_map_of_mem _ hsum
      rw [Ideal.map_pow, Ideal.map_symm] at hm
      convert hm using 1
      simp [map_sum, hxv]) j
  have h2 : e (e.symm (c j)) ∈ p := h1
  rwa [hc'] at h2

end Foliation.AllRanks.Global.Assembly
