import Desingularization.FunctorialResolution.AdicRegularityDescent.ModBijectivity
universe u

namespace Desingularization.FunctorialResolution.AdicRegularityDescent

open Desingularization.FunctorialResolution.FormalTubes.AdicApproximation Desingularization.FunctorialResolution.FormalTubes

abbrev AwayMvPolynomial (k R : Type u) [Field k] [CommRing R] [Algebra k R] (σZ : Type) (s : MvPolynomial σZ k) :=
  Localization.Away (MvPolynomial.map (algebraMap k R) s)

section

variable {k R R' : Type u} [Field k] [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R'] {σZ : Type}

theorem map_map_algebraMap_eq (f : R →ₐ[k] R') (s : MvPolynomial σZ k) :
    MvPolynomial.map (f : R →+* R') (MvPolynomial.map (algebraMap k R) s) = MvPolynomial.map (algebraMap k R') s := by
  rw [MvPolynomial.map_map, AlgHom.comp_algebraMap]

theorem isLocalization_away_map_map (f : R →ₐ[k] R') (s : MvPolynomial σZ k) :
    IsLocalization.Away (MvPolynomial.map (f : R →+* R') (MvPolynomial.map (algebraMap k R) s)) (AwayMvPolynomial k R' σZ s) := by
  rw [map_map_algebraMap_eq]
  infer_instance

noncomputable def awayMvPolynomialMap (f : R →ₐ[k] R') (s : MvPolynomial σZ k) : AwayMvPolynomial k R σZ s →+* AwayMvPolynomial k R' σZ s :=
  letI := isLocalization_away_map_map f s
  IsLocalization.Away.map (AwayMvPolynomial k R σZ s) (AwayMvPolynomial k R' σZ s) (MvPolynomial.map (f : R →+* R'))
    (MvPolynomial.map (algebraMap k R) s)

theorem awayMvPolynomialMap_algebraMap (f : R →ₐ[k] R') (s : MvPolynomial σZ k) (p : MvPolynomial σZ R) :
    awayMvPolynomialMap f s (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.map (f : R →+* R') p) := by
  have := isLocalization_away_map_map f s
  unfold awayMvPolynomialMap IsLocalization.Away.map
  exact IsLocalization.map_eq _ _

theorem modBijective_awayMvPolynomialMap (f : R →ₐ[k] R') (s : MvPolynomial σZ k) (t : R) (h : ∀ n, BijectiveModPower (f : R →+* R') t n) :
    ∀ n, BijectiveModPower (awayMvPolynomialMap f s) (algebraMap (MvPolynomial σZ R) (AwayMvPolynomial k R σZ s) (MvPolynomial.C t)) n := by
  intro n
  have := isLocalization_away_map_map f s
  exact modBijective_awayMap (MvPolynomial.map (f : R →+* R')) (MvPolynomial.C t) (MvPolynomial.map (algebraMap k R) s)
    (AwayMvPolynomial k R σZ s) (AwayMvPolynomial k R' σZ s) n (modBijective_mvPolynomialMap _ _ n (h n))

end

theorem regularOver_comap_map_of_modBijective {S₁ S₂ D : Type u} [CommRing S₁] [CommRing S₂] [CommRing D] [IsNoetherianRing S₁]
    [IsNoetherianRing S₂] [IsNoetherianRing D] (f₁ : S₁ →+* D) (f₂ : S₂ →+* D) (t₁ : S₁) (t₂ : S₂)
    (ht₁ : t₁ ∈ nonZeroDivisors S₁) (ht₂ : t₂ ∈ nonZeroDivisors S₂) (hD : f₁ t₁ = f₂ t₂)
    (hDn : f₁ t₁ ∈ nonZeroDivisors D) (h₁ : ∀ n, BijectiveModPower f₁ t₁ n) (h₂ : ∀ n, BijectiveModPower f₂ t₂ n)
    (J : Ideal S₁) (k₀ : ℕ) (hJ : t₁ ^ k₀ ∈ J) (hreg : RegularOverParameter J t₁) :
    RegularOverParameter ((J.map f₁).comap f₂) t₂ ∧ ((J.map f₁).comap f₂).map f₂ = J.map f₁ := by
  have e₁ := regularOverAdicApproximation S₁ D f₁ t₁ ht₁ hDn (fun n => h₁ n) J k₀ hJ
  have hmem : f₂ t₂ ^ k₀ ∈ J.map f₁ := by
    rw [← hD, ← map_pow]
    exact Ideal.mem_map_of_mem _ hJ
  have hmap : ((J.map f₁).comap f₂).map f₂ = J.map f₁ :=
    map_comap_eq_of_approx f₂ t₂ k₀ (h₂ k₀).1 _ hmem
  have hk : t₂ ^ k₀ ∈ (J.map f₁).comap f₂ := by
    rw [Ideal.mem_comap, map_pow]
    exact hmem
  have hDn₂ : f₂ t₂ ∈ nonZeroDivisors D := hD ▸ hDn
  refine ⟨?_, hmap⟩
  have e₂ := regularOverAdicApproximation S₂ D f₂ t₂ ht₂ hDn₂ (fun n => h₂ n) _ k₀ hk
  rw [e₂, hmap, ← hD]
  exact e₁.mp hreg

end Desingularization.FunctorialResolution.AdicRegularityDescent
