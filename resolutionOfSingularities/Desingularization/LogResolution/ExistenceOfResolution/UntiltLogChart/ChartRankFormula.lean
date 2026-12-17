import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.FlatnessOverIntPolynomials
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.HeightAndTranscendenceDegree
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.TranscendenceDegreeOverIntegers
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ZariskiChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IntegerChartRank
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartRankFormula
section

open MvPolynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.mem_of_one_not_mem_spanIn {k K : Type u} [CommRing k] [Field K] [Algebra k K] (A : Subalgebra k K)
    (Q0 : Ideal A) [Q0.IsPrime] (y : A) (h : (1 : K) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A Q0) {(y : K)}) : y ∈ Q0 := by
  by_contra hy
  apply h
  have hy0 : (y : K) ≠ 0 := fun h0 => hy (by rw [show y = 0 from Subtype.ext h0]; exact Q0.zero_mem)
  have hinv : (y : K)⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A Q0 := Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
  have : (⟨(y : K)⁻¹, hinv⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A Q0) • (y : K) ∈ Submodule.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A Q0) {(y : K)} :=
    Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  rw [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hy0] at this
  exact this

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.trdegAddOneEqChartRank (k : Type u) [CommRing k] : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrdegAddOneEqChartRank k := by
  intro M hM K _ _ _ p _ π U c hZ
  obtain ⟨R, ⟨Q0, hQ0, rfl⟩, h1⟩ := hZ
  have hx : c.σ (∏ i, c.C.coord i ^ c.C.α i) ∈ Q0 := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.mem_of_one_not_mem_spanIn c.A Q0
    rw [← c.pi _ ⟨Q0, hQ0, rfl⟩]; exact h1
  have := hM
  let _ : Algebra (MvPolynomial (Fin c.n) ℤ) c.S := c.C.τ.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin c.n) ℤ) c.S := c.C.etale
  have : Algebra.EssFiniteType (MvPolynomial (Fin c.n) ℤ) c.S := c.C.eft
  rw [map_prod] at hx
  obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hQ0)).1 hx
  rw [map_pow] at hi
  have hαi : c.C.α i ≠ 0 := by
    intro h0; rw [h0, pow_zero] at hi; exact hQ0.ne_top ((Ideal.eq_top_iff_one _).2 hi)
  have hti : c.σ (c.C.coord i) ∈ Q0 := hQ0.mem_of_pow_mem _ hi
  have hP : (RingHom.ker c.σ).IsPrime := RingHom.ker_isPrime _
  have hQ' : (Q0.comap c.σ).IsPrime := Ideal.comap_isPrime _ _
  have hPQ : RingHom.ker c.σ ≤ Q0.comap c.σ := fun x hx => by
    rw [Ideal.mem_comap, (RingHom.mem_ker).1 hx]; exact Q0.zero_mem
  set w := c.C.coord i ^ (c.C.α i - 1) * (∏ j ∈ Finset.univ.erase i, c.C.coord j ^ c.C.α j) * c.C.g with hw
  have hFF : c.C.equation p = ((p : ℤ) : c.S) - algebraMap (MvPolynomial (Fin c.n) ℤ) c.S (X i) * w := by
    have e1 : c.C.coord i ^ c.C.α i = c.C.coord i * c.C.coord i ^ (c.C.α i - 1) := by
      rw [← pow_succ']; congr 1; omega
    have e2 : algebraMap (MvPolynomial (Fin c.n) ℤ) c.S (X i) = c.C.coord i := rfl
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), e1, e2, hw, Int.cast_natCast]
    ring
  have hp0 : ((p : ℤ)) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hq1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.height_comap_eq_one (c.C.equation p) (RingHom.ker c.σ) (Q0.comap c.σ) c.ker hPQ (p : ℤ) hp0 i w hFF hti
  set q := (RingHom.ker c.σ).comap (algebraMap (MvPolynomial (Fin c.n) ℤ) c.S) with hqdef
  have hqC : ∀ c0 : ℤ, c0 ≠ 0 → MvPolynomial.C c0 ∉ q := by
    intro c0 hc0 hmem
    apply hc0
    rw [hqdef, Ideal.mem_comap, RingHom.mem_ker, eq_intCast MvPolynomial.C c0, map_intCast,
      map_intCast] at hmem
    have hK : ((c0 : c.A) : K) = 0 := by rw [hmem]; rfl
    push_cast at hK
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.intCast_injective_field (k := k) (K := K) M
    rw [map_zero, eq_intCast]; exact hK
  obtain ⟨h, d, hh, hd, hs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.height_add_trdeg_residueField_eq q hqC
  have hh1 : h = 1 := by
    rw [hq1] at hh; exact_mod_cast hh.symm
  have hqint : ∀ c0 : ℤ, (c0 : q.ResidueField) = 0 → c0 = 0 := by
    intro c0 h0
    by_contra hc0
    apply hqC c0 hc0
    have h2 : algebraMap (MvPolynomial (Fin c.n) ℤ ⧸ q) q.ResidueField (c0 : MvPolynomial (Fin c.n) ℤ ⧸ q) = 0 := by
      rw [map_intCast]; exact h0
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h2
    rw [eq_intCast MvPolynomial.C c0, ← Ideal.Quotient.eq_zero_iff_mem, map_intCast]; exact h2
  have hP1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.trdeg_residueField_of_unramified (T := MvPolynomial (Fin c.n) ℤ) (S := c.S) (RingHom.ker c.σ) hqint d hd
  have hK1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.trdeg_int_eq_trdeg_residueField_ker c.A c.σ c.surj c.chart.2.1
  have hk := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.trdeg_eq_trdeg_int_of_isLocalization (k := k) (K := K) M
  rw [hk, hK1, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.trdeg_int_algebra_irrelevant _ _ _, hP1]
  subst hh1
  have : d + 1 = c.n := by omega
  exact_mod_cast this

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartRankFormula
