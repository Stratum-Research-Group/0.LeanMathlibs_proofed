import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.ToroidalChartUnits
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
namespace MonomialSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NonnegOrthant
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem algebraMap_mem_monomialSubalgebra (A : Subalgebra k K) {r l : ℕ} (e : Fin r → Kˣ) (v : Fin l → K')
    (S : Set ((Fin r → ℤ) × (Fin l → ℤ))) {a : K} (ha : a ∈ A) : algebraMap K K' a ∈ monomialSubalgebra A e v S :=
  Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩))

def HasDenominatorOutsidePrime (A : Subalgebra k K) (B : Subalgebra k K') (𝔭 : Ideal A) (x : K') : Prop :=
  ∃ s : A, s ∉ 𝔭 ∧ algebraMap K K' (s : K) * x ∈ B

theorem hasDenominatorOutsidePrime_zero (A : Subalgebra k K) (B : Subalgebra k K') (𝔭 : Ideal A) (hp : 𝔭.IsPrime) : HasDenominatorOutsidePrime A B 𝔭 0 :=
  ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩

theorem hasDenominatorOutsidePrime_add (A : Subalgebra k K) (B : Subalgebra k K') (𝔭 : Ideal A) (hp : 𝔭.IsPrime)
    (hAB : ∀ a : A, algebraMap K K' (a : K) ∈ B) {x y : K'} (hx : HasDenominatorOutsidePrime A B 𝔭 x) (hy : HasDenominatorOutsidePrime A B 𝔭 y) :
    HasDenominatorOutsidePrime A B 𝔭 (x + y) := by
  obtain ⟨s, hs, hsx⟩ := hx
  obtain ⟨t, ht, hty⟩ := hy
  refine ⟨s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
  have : algebraMap K K' ((s * t : A) : K) * (x + y) =
      algebraMap K K' (t : K) * (algebraMap K K' (s : K) * x) + algebraMap K K' (s : K) * (algebraMap K K' (t : K) * y) := by
    rw [Subalgebra.coe_mul, map_mul]; ring
  rw [this]
  exact B.add_mem (B.mul_mem (hAB t) hsx) (B.mul_mem (hAB s) hty)

theorem hasDenominatorOutsidePrime_sum (A : Subalgebra k K) (B : Subalgebra k K') (𝔭 : Ideal A) (hp : 𝔭.IsPrime)
    (hAB : ∀ a : A, algebraMap K K' (a : K) ∈ B) {ι : Type*} (t : Finset ι) (f : ι → K')
    (hf : ∀ i ∈ t, HasDenominatorOutsidePrime A B 𝔭 (f i)) : HasDenominatorOutsidePrime A B 𝔭 (∑ i ∈ t, f i) :=
  Finset.sum_induction f (HasDenominatorOutsidePrime A B 𝔭) (fun _ _ => hasDenominatorOutsidePrime_add A B 𝔭 hp hAB) (hasDenominatorOutsidePrime_zero A B 𝔭 hp) hf

theorem laurentMonomial_zero {l : ℕ} (v : Fin l → K') : laurentMonomial v 0 = 1 := by simp [laurentMonomial]

theorem valuation_nonneg_of_mem_monomialSubalgebra_saturation (A : Subalgebra k K) {r l : ℕ} (e : Fin r → Kˣ) (v : Fin l → K')
    (M0 : AddSubmonoid ((Fin r → ℤ) × (Fin l → ℤ))) (w : AddValuation K (WithTop ℤ)) (hw : ∀ a ∈ A, 0 ≤ w a)
    (lam : ((Fin r → ℤ) × (Fin l → ℤ)) →+ ℤ) (hwe : ∀ a, w (unitMonomial e a) = ((lam (a, 0) : ℤ) : WithTop ℤ))
    (hlam : ∀ q ∈ M0, 0 ≤ lam q) (ν : AddValuation K' (WithTop ℤ))
    (hν : ∀ (D : Finset (Fin l → ℤ)) (c : (Fin l → ℤ) → K),
      ν (∑ b ∈ D, algebraMap K K' (c b) * laurentMonomial v b) =
        D.inf (fun b => w (c b) + (((∑ j, lam (0, Pi.single j 1) * b j : ℤ)) : WithTop ℤ))) :
    ∀ x ∈ monomialSubalgebra A e v (saturation M0), 0 ≤ ν x := by
  have hup : ∀ a : K, ν (algebraMap K K' a) = w a := by
    intro a
    have := hν {0} (fun _ => a)
    simpa [laurentMonomial_zero] using this
  have hmono : ∀ q : (Fin r → ℤ) × (Fin l → ℤ), ν (algebraMap K K' (unitMonomial e q.1) * laurentMonomial v q.2) = ((lam q : ℤ) : WithTop ℤ) := by
    intro q
    have := hν {q.2} (fun _ => unitMonomial e q.1)
    rw [Finset.sum_singleton, Finset.inf_singleton, hwe] at this
    rw [this, ← WithTop.coe_add, ← addMonoidHom_apply_eq_add_sum_single]
  let T : Subalgebra k K' :=
    { carrier := {x | 0 ≤ ν x}
      mul_mem' := fun {x y} hx hy => by
        show 0 ≤ ν (x * y); rw [AddValuation.map_mul]; exact add_nonneg hx hy
      one_mem' := by show 0 ≤ ν 1; rw [AddValuation.map_one]
      add_mem' := fun {x y} hx hy => le_trans (le_min hx hy) (AddValuation.map_add ν x y)
      zero_mem' := by show 0 ≤ ν 0; rw [AddValuation.map_zero]; exact le_top
      algebraMap_mem' := fun c => by
        show 0 ≤ ν (algebraMap k K' c)
        rw [IsScalarTower.algebraMap_apply k K K', hup]
        exact hw _ (A.algebraMap_mem c) }
  have hle : monomialSubalgebra A e v (saturation M0) ≤ T := by
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rintro x hx
      obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hx
      show 0 ≤ ν (algebraMap K K' a)
      rw [hup]; exact hw a ha
    · rintro x ⟨q, ⟨m, hm, hmq⟩, rfl⟩
      show 0 ≤ ν (algebraMap K K' (unitMonomial e q.1) * laurentMonomial v q.2)
      rw [hmono]
      have h1 := hlam _ hmq
      rw [map_nsmul, nsmul_eq_mul] at h1
      have h2 : 0 ≤ lam q := by
        by_contra h
        have := mul_neg_of_pos_of_neg (Int.natCast_pos.2 hm) (not_le.1 h); omega
      exact_mod_cast h2
  exact fun x hx => hle hx
end

end MonomialSubalgebra
end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
