import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAndCarriers
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RescaleAgreement
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ballCarrier : BallCarrier k := by
  intro K _ _ ι A₀ A p x v hChart hA₀ hTA hKeep hTr hv htop hS hx0
  obtain ⟨S, hPG, hSf⟩ := hS
  have hq1 : 1 < ringExpChar K := hPG.1
  have hSr : ∀ s ∈ S, p.τ s ∈ (RescaledSeries.rescaleMap (σ := Fin p.N) A p.T hTA).range :=
    fun s hs =>
      RescaledSeries.mem_range_rescaleMap_of_translates A p.T hTA p.τ x p.ε hTr hx0 s (hA₀ (hPG.2.1 hs)) (hSf s hs)
  have hdiv : ∀ f ∈ A₀, ∀ d, ∃ c ∈ A, coeff d (p.τ f) = p.T ^ d.degree * c :=
    fun f hf =>
      RescaledSeries.exists_coeff_eq_pow_degree_mul_of_agreesWithRescaleBelow A p.T hTA (ringExpChar K) hq1 (p.τ f)
        (fun n => RescaledSeries.agreesWithRescaleBelow_expChar_pow_of_isPGenerating A₀ A hA₀ p.τ p.id0 p.T hTA S hPG hSr n f hf)
  have hG : ∀ g ∈ (A₀ : Set K), ∀ n : ℕ, IsRationalModulo (A : Set K) (p.T ^ n) (p.τ g) :=
    fun g hg n => RescaledSeries.isRationalModulo_pow_of_coeff_eq_pow_degree_mul A p.T hTA (p.τ g) (hdiv g hg) n
  refine ⟨hTA, hKeep, ?_, ?_⟩
  · exact RescaledSeries.isRationalModulo_pow_of_adjoin_eq_top A hChart p.τ p.id0 p.T hTA hKeep (A₀ : Set K)
      (fun g hg => hA₀ hg) hG (fun c => A₀.algebraMap_mem c) v hv htop
  · intro c
    exact RescaledSeries.exists_sub_C_eq_C_mul_of_coeff_eq_pow_degree_mul A p.T hTA (p.τ (algebraMap k K c))
      (hdiv _ (A₀.algebraMap_mem c)) _ (p.id0 _)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
