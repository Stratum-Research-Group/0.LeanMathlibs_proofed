import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.BoundaryCoordinateMatching
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.PBasisDerivations.PBasisKaehlerDifferential
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PrimeCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {p : ℕ} [Fact p.Prime]

theorem exists_eq_add_mul_coord_of_mul_coord_eq {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S) {l l' : Fin n} (hne : l ≠ l') {β γ δ : S}
    (h : β * C.coord l = γ * C.coord l' + δ * p) : ∃ a b c : S, β = a * p + b * C.coord l + c * C.coord l' := by
  let mk := Ideal.Quotient.mk (Ideal.span {(p : S)})
  have hp : mk (p : S) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  have key : ∃ b c, mk β = b * mk (C.coord l) + c * mk (C.coord l') := by
    rcases subsingleton_or_nontrivial (S ⧸ Ideal.span {(p : S)}) with hs | hs
    · exact ⟨0, 0, Subsingleton.elim _ _⟩
    haveI : CharP (S ⧸ Ideal.span {(p : S)}) p :=
      (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by rw [← map_natCast mk]; exact hp)
    obtain ⟨D, hD⟩ := MixedTaylorPresentation.PBasisKaehler.exists_dual_derivations_of_isPBasisOfRing p (fun i => mk (C.coord i)) C.fpair.2.2
    have e := congrArg (fun x => D l (mk x)) h
    simp only [map_add, map_mul, hp, mul_zero, add_zero, Derivation.leibniz, hD, if_true, if_neg hne, smul_eq_mul,
      map_zero] at e
    exact ⟨-D l (mk β), D l (mk γ), by linear_combination e⟩
  obtain ⟨b, c, e⟩ := key
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (e.trans (by simp [mk] :
    _ = mk (b * C.coord l + c * C.coord l'))))
  exact ⟨a, b, c, by linear_combination -ha⟩

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {π : IdealSheaf k K} {U : PointSpace k K}

theorem coordinateValue_ne_mul_coordinateValue (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {q : Ideal c.A} (hq : q.IsPrime) {l l' : Fin c.n} (hne : l ≠ l')
    (hα' : c.C.α l' ≠ 0) (hl : c.xA l ∈ q) (hl' : c.xA l' ∈ q)
    {w : K} (hw : w ∈ localizationAt c.A q) (he : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue c l = w * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue c l') : False := by
  classical
  obtain ⟨a, b, hb, rfl⟩ := (ExistsZariskiChartOnPolynomialExtension.mem_localizationAt_iff hq).1 hw
  have hb0 := ExistsZariskiChartOnPolynomialExtension.coe_ne_zero_of_not_mem hb
  have hrel : b * c.xA l = a * c.xA l' := Subtype.ext (by
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue] at he
    simp only [Subalgebra.coe_mul]; rw [he]; field_simp)
  obtain ⟨β, hβ⟩ := Ideal.Quotient.mk_surjective (c.fch.ι b)
  obtain ⟨γ, hγ⟩ := Ideal.Quotient.mk_surjective (c.fch.ι a)
  have hx : c.C.coord l' ∣ c.C.monomial := (dvd_pow_self _ hα').trans (Finset.dvd_prod_of_mem (fun i => c.C.coord i ^ c.C.α i) (Finset.mem_univ l'))
  obtain ⟨z, hz⟩ := hx
  have e1 := congrArg c.fch.ι hrel
  rw [map_mul, map_mul, c.hx, c.hx, ← hβ, ← hγ, ← map_mul, ← map_mul, Ideal.Quotient.eq] at e1
  obtain ⟨δ, hδ⟩ := Ideal.mem_span_singleton'.1 e1
  obtain ⟨a₁, b₁, c₁, e2⟩ := exists_eq_add_mul_coord_of_mul_coord_eq c.C hne (β := β) (γ := γ - δ * z * c.C.g) (δ := δ) (by
    rw [StrictLogChart.definingEquation, hz] at hδ; linear_combination -hδ)
  obtain ⟨r₁, y₁, h₁⟩ := (c.fch.modπ 1).1 b₁
  obtain ⟨r₂, y₂, h₂⟩ := (c.fch.modπ 1).1 c₁
  have hF : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (p : c.S) = Ideal.Quotient.mk _ (c.C.monomial * c.C.g) :=
    Ideal.Quotient.eq.2 (Ideal.subset_span rfl)
  have hm := (c.fch.modπ 1).2 (b - r₁ * c.xA l - r₂ * c.xA l') ⟨a₁ * c.C.g + y₁ * c.C.coord l + y₂ * c.C.coord l', by
    rw [map_sub, map_sub, map_mul, map_mul, c.hx, c.hx, ← hβ, e2]
    simp only [map_add, map_mul, pow_one] at h₁ h₂ hF ⊢
    linear_combination Ideal.Quotient.mk _ a₁ * hF + Ideal.Quotient.mk _ (c.C.coord l) * h₁ +
      Ideal.Quotient.mk _ (c.C.coord l') * h₂⟩
  rw [pow_one] at hm
  have hπ : (∏ i, c.xA i ^ c.C.α i) ∈ q :=
    q.mem_of_dvd ((dvd_pow_self _ hα').trans (Finset.dvd_prod_of_mem (fun i => c.xA i ^ c.C.α i) (Finset.mem_univ l'))) hl'
  have := (Ideal.span_singleton_le_iff_mem q).2 hπ hm
  exact hb (by convert q.add_mem (q.add_mem this (q.mul_mem_left r₁ hl)) (q.mul_mem_left r₂ hl') using 1; ring)
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
