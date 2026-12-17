import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.HomogeneityOfSurjection
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalHomogeneousProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LaurentAdjoin
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem isIntegral_of_le {B C : Subalgebra Λ K} (h : B ≤ C) {x : K} (hx : IsIntegral B x) : IsIntegral C x := by
  obtain ⟨P, hP, hPx⟩ := hx
  refine ⟨P.map (Subalgebra.inclusion h).toRingHom, hP.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hPx

theorem le_localizationAt (B : Subalgebra Λ K) (q : Ideal B) : B ≤ localizationAt B q :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem mem_of_forall_mem_localizationAt {B : Subalgebra Λ K} {x : K} (h : ∀ q : Ideal B, q.IsMaximal → x ∈ localizationAt B q) :
    x ∈ B := by
  by_contra hx
  let I : Ideal B :=
    { carrier := {b | (b : K) * x ∈ B}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_add, add_mul] at *; exact B.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c b hb => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, mul_assoc] at *; exact B.mul_mem c.2 hb }
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : B) ∈ I := htop ▸ Submodule.mem_top
    apply hx
    simpa [I] using h1
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨a, b, hb, hxab⟩ := (mem_localizationAt_iff hm.isPrime).1 (h m hm)
  have hb0 : (b : K) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact m.zero_mem)
  apply hb
  apply hIm
  show (b : K) * x ∈ B
  rw [hxab, mul_div_cancel₀ _ hb0]
  exact a.2

variable [FaithfulSMul Λ K]

theorem isNormalAffineChart_of_spec_subset {B A : Subalgebra Λ K} (hfg : B.FG) (hA : IsNormalAffineChart A) (hsub : spec B ⊆ spec A)
    {R : Subalgebra Λ K} (hR : R ∈ spec B) : IsNormalAffineChart B := by
  refine ⟨hfg, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
    obtain ⟨q, hq, rfl⟩ := hR
    obtain ⟨q', hq', hRq'⟩ := hsub ⟨q, hq, rfl⟩
    have ha' : a ∈ localizationAt B q := hRq' ▸ le_localizationAt A q' ha
    have hb' : b ∈ localizationAt B q := hRq' ▸ le_localizationAt A q' hb
    obtain ⟨a1, a2, ha2, rfl⟩ := (mem_localizationAt_iff hq).1 ha'
    obtain ⟨b1, b2, hb2, rfl⟩ := (mem_localizationAt_iff hq).1 hb'
    have ha20 : (a2 : K) ≠ 0 := fun h0 => ha2 (by rw [show a2 = 0 from Subtype.ext h0]; exact q.zero_mem)
    have hb20 : (b2 : K) ≠ 0 := fun h0 => hb2 (by rw [show b2 = 0 from Subtype.ext h0]; exact q.zero_mem)
    have hb10 : (b1 : K) ≠ 0 := fun h0 => hb0 (by rw [h0, zero_div])
    refine ⟨(a1 : K) * b2, B.mul_mem a1.2 b2.2, (a2 : K) * b1, B.mul_mem a2.2 b1.2,
      mul_ne_zero ha20 hb10, ?_⟩
    field_simp
  · refine mem_of_forall_mem_localizationAt fun q hq => ?_
    obtain ⟨q', hq', hRq'⟩ := hsub ⟨q, hq.isPrime, rfl⟩
    have hx' : IsIntegral (localizationAt B q) x := isIntegral_of_le (le_localizationAt B q) hx
    rw [hRq'] at hx' ⊢
    exact mem_localizationAt_of_isIntegral hq' hA.2.2 x hx'
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem exists_eq_mul_inv_pow_of_mem_adjoin {C : Subalgebra Λ K} {h x : K} (hh : h ∈ C) (h0 : h ≠ 0)
    (hx : x ∈ Algebra.adjoin Λ ((C : Set K) ∪ {h⁻¹})) :
    ∃ c ∈ C, ∃ n : ℕ, x = c * h⁻¹ ^ n := by
  induction hx using Algebra.adjoin_induction with
  | mem s hs =>
    rcases hs with hs | hs
    · exact ⟨s, hs, 0, by simp⟩
    · exact ⟨1, C.one_mem, 1, by rw [Set.mem_singleton_iff.1 hs]; simp⟩
  | algebraMap r => exact ⟨_, C.algebraMap_mem r, 0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc, n, rfl⟩ := ha
    obtain ⟨d, hd, m, rfl⟩ := hb
    refine ⟨c * h ^ m + d * h ^ n,
      C.add_mem (C.mul_mem hc (C.pow_mem hh _)) (C.mul_mem hd (C.pow_mem hh _)), n + m, ?_⟩
    rw [inv_pow, inv_pow, inv_pow]
    field_simp
    ring
  | mul a b _ _ ha hb =>
    obtain ⟨c, hc, n, rfl⟩ := ha
    obtain ⟨d, hd, m, rfl⟩ := hb
    exact ⟨c * d, C.mul_mem hc hd, n + m, by ring⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalHomogeneousProduct
