import Desingularization.MathlibCompat.RingHom
import Foliation.Curves.GaloisCharts.GoodnessSaturationCoarseModel
import Foliation.Curves.GaloisCharts.MonicSeparablePresentationEtale
import Foliation.Curves.GaloisCharts.TopChartGaloisFieldFacts

open Polynomial

universe u

namespace Foliation.Curves.GaloisCharts

open GaloisCharts

theorem existsAbelianEtaleQuotientChart : ExistsAbelianEtaleQuotientChart.{u} := by
  intro k K L _ _ _ _ _ _ _ _ _ _ m G g ζ hm hG hg hζ hadj B _hBfg _hBfrac _hBsm hζB hBstab
  classical
  have hB : ∀ σ : L ≃ₐ[K] L, ∀ b ∈ B, σ b ∈ B := by
    intro σ b hb
    rw [← hBstab σ]
    exact ⟨b, hb, rfl⟩
  let N : Subgroup (L ≃ₐ[K] L) := MulAction.stabilizer (L ≃ₐ[K] L) ζ
  have hN : ∀ σ : N, (σ : L ≃ₐ[K] L) ζ = ζ := fun σ => MulAction.mem_stabilizer_iff.mp σ.2
  letI instCG : CommGroup N :=
    { (inferInstance : Group N) with
      mul_comm := fun σ τ => Subtype.ext (algEquiv_commute_of_map_primitiveRoot_eq m G g ζ hm hG hg hζ hadj σ τ (hN σ) (hN τ)) }
  have instF : Finite N := inferInstance
  letI act : MulSemiringAction N B :=
    { smul := fun σ b => ⟨(σ : L ≃ₐ[K] L) b, hB σ b b.2⟩
      one_smul := fun b => Subtype.ext rfl
      mul_smul := fun σ τ b => Subtype.ext rfl
      smul_zero := fun σ => Subtype.ext (_root_.map_zero _)
      smul_add := fun σ a b => Subtype.ext (_root_.map_add _ _ _)
      smul_one := fun σ => Subtype.ext (_root_.map_one _)
      smul_mul := fun σ a b => Subtype.ext (_root_.map_mul _ _ _) }
  have hsmul : ∀ (σ : N) (b : B), ((σ • b : B) : L) = (σ : L ≃ₐ[K] L) b := fun _ _ => rfl
  have comm : SMulCommClass N k B := ⟨fun σ c b => by
    apply Subtype.ext
    rw [hsmul, Subalgebra.coe_smul, Subalgebra.coe_smul, hsmul, ← algebraMap_smul K c (b : L), _root_.map_smul,
      algebraMap_smul]⟩
  let R := comapBaseField k K B
  let S := FixedPoints.subring B N
  have hmemR : ∀ a : R, algebraMap K L (a : K) ∈ B := fun a => a.2
  let ψ : R →+* S :=
    { toFun := fun a => ⟨⟨algebraMap K L a, hmemR a⟩, fun σ => Subtype.ext ((σ : L ≃ₐ[K] L).commutes _)⟩
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have hψinj : Function.Injective ψ := fun a b h =>
    Subtype.ext ((algebraMap K L).injective (congrArg (fun s : S => ((s : B) : L)) h))
  letI : Algebra R S := ψ.toAlgebra
  let x : S := ⟨⟨ζ, hζB⟩, fun σ => Subtype.ext (hN σ)⟩
  let ι : S →+* L := B.val.toRingHom.comp S.subtype
  have hι : Function.Injective ι := fun a b h => Subtype.ext (Subtype.ext h)
  have hιψ : ι.comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K) := by ext a; rfl
  have heval : ∀ p : R[X], ι (aeval x p) = aeval ζ (p.map (algebraMap R K)) := by
    intro p
    rw [aeval_def, hom_eval₂, hιψ, aeval_def, eval₂_map]
    rfl
  have hint : IsIntegral K ζ := Algebra.IsIntegral.isIntegral ζ
  have hlifts : minpoly K ζ ∈ lifts (algebraMap R K) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨(minpoly K ζ).coeff n, minpoly_primitiveRoot_coeff_mem k m ζ hm hζ B hζB n⟩, rfl⟩
  obtain ⟨Φ, hΦmap, -, hΦmon⟩ := lifts_and_natDegree_eq_and_monic hlifts (minpoly.monic hint)
  have hx : aeval x Φ = 0 := hι (by rw [heval, hΦmap, minpoly.aeval, _root_.map_zero])
  have hRK : Function.Injective (algebraMap R K) := fun a b h => Subtype.ext h
  have hker : ∀ p : R[X], aeval x p = 0 → Φ ∣ p := by
    intro p hp
    have h1 : aeval ζ (p.map (algebraMap R K)) = 0 := by rw [← heval, hp, _root_.map_zero]
    have h2 : minpoly K ζ ∣ p.map (algebraMap R K) := minpoly.dvd K ζ h1
    rw [← modByMonic_eq_zero_iff_dvd hΦmon]
    apply Polynomial.map_injective (algebraMap R K) hRK
    rw [map_modByMonic _ hΦmon, hΦmap, Polynomial.map_zero,
      modByMonic_eq_zero_iff_dvd (minpoly.monic hint)]
    exact h2
  have hcop : IsCoprime Φ (derivative Φ) := by
    obtain ⟨h, hh⟩ := hker (X ^ m - 1) (hι (by rw [heval]; simp [hζ.pow_eq_one]))
    have hc : IsCoprime (X ^ m - 1 : R[X]) (derivative (X ^ m - 1)) := by
      set c : R := algebraMap k R ((m : k)⁻¹)
      have hcm : c * (m : R) = 1 := by
        rw [← _root_.map_natCast (algebraMap k R), ← _root_.map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),
          _root_.map_one]
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      refine ⟨-1, C c * X, ?_⟩
      rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero, Nat.add_sub_cancel]
      have : C c * C (((n + 1 : ℕ) : R)) = 1 := by rw [← C_mul, hcm, C_1]
      linear_combination (X ^ (n + 1) : R[X]) * this
    rw [hh, derivative_mul] at hc
    have h3 := hc.of_mul_left_left
    rw [IsCoprime.add_mul_left_right_iff] at h3
    exact h3.of_mul_right_left
  have hgen : Algebra.adjoin R {x} = ⊤ := by
    rw [eq_top_iff]
    intro s _
    have hsfix : ∀ τ : L ≃ₐ[K] L, τ ζ = ζ → τ ((s : B) : L) = (s : B) := by
      intro τ hτ
      have := s.2 ⟨τ, MulAction.mem_stabilizer_iff.mpr hτ⟩
      exact congrArg (fun b : B => (b : L)) this
    obtain ⟨t, htB, hts⟩ := exists_expansion_in_primitiveRoot_powers k m ζ hm hζ B hζB hB ((s : B) : L) (s : B).2 hsfix
    have hs : s = ∑ j ∈ Finset.range m, algebraMap R S ⟨t j, htB j⟩ * x ^ j := by
      apply hι
      rw [RingHom.map_finsetSum]
      change ((s : B) : L) = _
      rw [hts]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [_root_.map_mul, _root_.map_pow]
      rfl
    rw [hs]
    exact Subalgebra.sum_mem _ (fun j _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton R x) j))
  refine ⟨N, instCG, instF, act, comm, ψ, ?_, fun a => rfl, ?_⟩
  · have hE : Algebra.Etale R S := etale_of_monic_coprime_derivative Φ hΦmon hcop x hx hgen hker
    exact (RingHom.etale_algebraMap (R := R) (S := S)).mpr hE
  · intro P hP
    have hxint : IsIntegral R x := ⟨Φ, hΦmon, by rw [← aeval_def]; exact hx⟩
    have hInt : Algebra.IsIntegral R S := ⟨fun s =>
      (adjoin_le_integralClosure hxint) (hgen ▸ Algebra.mem_top : s ∈ Algebra.adjoin R {x})⟩
    obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P ⊥
      (Ideal.comap_bot_le_of_injective (algebraMap R S) hψinj)
    exact ⟨Q, hQ, hQc⟩

end Foliation.Curves.GaloisCharts
