import Desingularization.FunctorialResolution.GoodSetups.Conditions
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GoodSetups.NondegenerateBases
namespace Desingularization.FunctorialResolution.GoodSetups.Reduction
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.exists_base_of_steps (hS : _root_.Desingularization.FunctorialResolution.GoodSetups.AffineDomainShrinking.{u}) (hC : _root_.Desingularization.FunctorialResolution.GoodSetups.BoundaryComponentsFinite.{u}) (hP : _root_.Desingularization.FunctorialResolution.GoodSetups.PushedDivisorIdealsExist.{u})
    (hX : _root_.Desingularization.FunctorialResolution.GoodSetups.BasePolynomialIdealExists.{u}) : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodBaseExistsNearGeneralPoint.{u} := by
  intro k _ _ p _ _ s j R V ξ hξ
  obtain ⟨W, hW, hdom, a, w, haw, hgen, hIS⟩ := hS k p s j R V ξ hξ
  obtain ⟨𝔞, hnorm, hnd, hcan⟩ := _root_.Desingularization.FunctorialResolution.GoodSetups.exists_nowhereDense_normalization_ideal k p s j R W hW
  obtain ⟨r, cidx, hemp⟩ := hC k s j R W
  obtain ⟨d₀, hd⟩ := hP k p s j R W hW hdom 𝔞 hnorm hnd hcan cidx
  obtain ⟨𝔡, hpush, hcan𝔡⟩ := hd (2 * d₀) (by omega)
  obtain ⟨𝔟, hpoly, hcan𝔟⟩ :=
    hX k p s j R W hW hdom w hgen hIS 𝔞 cidx (2 * d₀) 𝔡 (even_two_mul d₀) hpush hnd hcan hcan𝔡 hemp
  exact ⟨W, hW, hdom, a, w, haw, 𝔞, 𝔟, r, cidx, 2 * d₀, 𝔡, hgen, hIS, hpush, hemp, hpoly,
    fun Y hY b₁ b₂ => ⟨hcan Y hY b₁ b₂, hcan𝔟 Y hY b₁ b₂, fun D => hcan𝔡 D Y hY b₁ b₂⟩⟩

end

end Desingularization.FunctorialResolution.GoodSetups.Reduction
