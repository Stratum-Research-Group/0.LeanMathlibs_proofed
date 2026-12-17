import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.ChartMaps
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.ChartPrime
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.FractionFieldEmbedding
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
import Desingularization.FunctorialResolution.SubringLocalization.SubringLocalization
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LocalSubring
open IsLocalRing

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Z : Ideal R} {c : K} {n : Fin r → ℤ}
  (Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) [Q.IsPrime]
  (A : Type u) [CommRing A] [Algebra R A] [IsLocalization.AtPrime A (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n))]
  (w0 : R) (hw : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField R w0 ≠ 0) (J : Ideal A) (hc : c ≠ 0) (hw0 : w0 ∈ Z) (hw0Q : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n hw0 ∉ Q)
  (hJ : J = Z.map (algebraMap R A))

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.monomialChart_mem_blowupLocalSubring (hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hgZ : (⟨_, hg⟩ : R) ∈ Z)
    (f : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) f ∈ _root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField Q A w0 hw J) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartPrime Q A w0 hw J hc hw0 hw0Q hJ) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_injective _ _ _ _ _) := by
  set RB := _root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField Q A w0 hw J) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartPrime Q A w0 hw J hc hw0 hw0Q hJ) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_injective _ _ _ _ _) with hRB
  let T : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
    { carrier := {f | algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) f ∈ RB}
      mul_mem' := fun {a b} ha hb => by
        show algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) (a * b) ∈ RB
        rw [map_mul]; exact RB.mul_mem ha hb
      one_mem' := by show algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) 1 ∈ RB; rw [map_one]; exact RB.one_mem
      add_mem' := fun {a b} ha hb => by
        show algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) (a + b) ∈ RB
        rw [map_add]; exact RB.add_mem ha hb
      zero_mem' := by show algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) 0 ∈ RB; rw [map_zero]; exact RB.zero_mem
      algebraMap_mem' := fun a => by
        show algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) (algebraMap k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) a) ∈ RB
        rw [← Subalgebra.coe_algebraMap R a]
        exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.algebraMap_mem_blowupLocalSubring Q A w0 hw J hc hw0 hw0Q hJ _ }
  have hle : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n ≤ T := Algebra.adjoin_le (by
    rintro _ (hf | ⟨x, hx, rfl⟩)
    · exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.algebraMap_mem_blowupLocalSubring Q A w0 hw J hc hw0 hw0Q hJ ⟨_, hf⟩
    · exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.mul_monomialInverse_mem_blowupLocalSubring Q A w0 hw J hc hw0 hw0Q hJ hg hgZ hx)
  exact hle f.2

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupLocalSubring_eq (hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hgZ : (⟨_, hg⟩ : R) ∈ Z) :
    _root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField Q A w0 hw J) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartPrime Q A w0 hw J hc hw0 hw0Q hJ) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_injective _ _ _ _ _) =
      _root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) Q (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField_injective _) := by
  ext y
  constructor
  · rintro ⟨b, b', hb', rfl⟩
    exact Subring.mul_mem _ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_mem Q A w0 hw J hc hw0 hw0Q hJ b) ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.notMem_blowupChartPrime_iff Q A w0 hw J hc hw0 hw0Q hJ b').1 hb').2
  · rintro ⟨f, d, hd, rfl⟩
    refine Subring.mul_mem _ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.monomialChart_mem_blowupLocalSubring Q A w0 hw J hc hw0 hw0Q hJ hg hgZ f) ?_
    have hdB := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.monomialChart_mem_blowupLocalSubring Q A w0 hw J hc hw0 hw0Q hJ hg hgZ d
    refine hdB.elim fun b hb => hb.elim fun b' hb' => ?_
    have hb'Q := hb'.1
    have he := hb'.2
    have hb'm := (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.notMem_blowupChartPrime_iff Q A w0 hw J hc hw0 hw0Q hJ b').1 hb'Q
    have hd0 := _root_.Desingularization.FunctorialResolution.SubringLocalization.map_ne_zero_of_notMem (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) Q (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField_injective _) hd
    have hb0 : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField Q A w0 hw J b ≠ 0 := by
      intro h; rw [h, zero_mul] at he; exact hd0 he
    have hbQ : b ∉ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartPrime Q A w0 hw J hc hw0 hw0Q hJ := by
      rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.notMem_blowupChartPrime_iff]
      refine ⟨hb0, ?_⟩
      have e : (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField Q A w0 hw J b)⁻¹ = (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) d)⁻¹ * (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField Q A w0 hw J b')⁻¹ := by
        have hb'0 := hb'm.1
        rw [he, mul_inv, inv_inv]; field_simp
      rw [e]; exact Subring.mul_mem _ (_root_.Desingularization.FunctorialResolution.SubringLocalization.inv_map_mem_localizationSubring _ _ _ hd) hb'm.2
    refine ⟨b', b, hbQ, ?_⟩
    rw [he, mul_inv, inv_inv, mul_comm]

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LocalSubring
