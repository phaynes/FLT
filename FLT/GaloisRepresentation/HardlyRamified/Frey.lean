/-
Copyright (c) 2025 Kevin Buzzard. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Buzzard
-/
module

public import FLT.GaloisRepresentation.HardlyRamified.Defs
public import FLT.GaloisRepresentation.HardlyRamified.Reducible
public import FLT.FreyCurve.Basic
public import FLT.EllipticCurve.Torsion
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The Frey curve gives a hardly ramified representation

We prove that the `ℓ`-torsion of the Frey curve attached to a Frey package
is a hardly ramified Galois representation, and that this representation is
irreducible.
-/

@[expose] public section

variable (P : FreyPackage)

open GaloisRepresentation

/-- The natural `ℤ_p`-algebra structure on `ℤ/pℤ`. -/
noncomputable local instance (p : ℕ) [Fact p.Prime] : Algebra ℤ_[p] (ZMod p) :=
  RingHom.toAlgebra PadicInt.toZMod

/-- We cannot hope to make a constructive decidable equality on `AlgebraicClosure ℚ` because
it is defined in a completely nonconstructive way, so we add the classical instance. -/
noncomputable instance : DecidableEq (AlgebraicClosure ℚ) := Classical.typeDecidableEq _

theorem FreyCurve.torsion_rank :
    haveI : Fact (P.p.Prime) := ⟨P.pp⟩
    Module.rank (ZMod P.p)
      ((P.freyCurve.map (algebraMap ℚ (AlgebraicClosure ℚ))).nTorsion P.p) = 2 := by
  letI : Fact (P.p.Prime) := ⟨P.pp⟩
  have hp0 : (P.p : AlgebraicClosure ℚ) ≠ 0 := by
    exact_mod_cast P.hppos.ne'
  obtain ⟨e⟩ :=
    (P.freyCurve.map (algebraMap ℚ (AlgebraicClosure ℚ))).n_torsion_dimension hp0
  let eL :
      (P.freyCurve.map (algebraMap ℚ (AlgebraicClosure ℚ))).nTorsion P.p ≃ₗ[ZMod P.p]
        (ZMod P.p) × (ZMod P.p) :=
    LinearEquiv.ofBijective (e.toAddMonoidHom.toZModLinearMap P.p) e.bijective
  exact eL.rank_eq.trans (by norm_num)

namespace FreyCurve

open Polynomial FLTMethodology.Torsion IsLocalRing
open IsDedekindDomain HeightOneSpectrum
open scoped NumberField

section Roots

variable {R L : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
  [Field L] [Algebra R L]

/-- Two distinct roots over a domain cannot coincide after a separable reduction. -/
private lemma roots_equal_of_residue_eq {f : R[X]} {a b : R}
    (hs : (f.map (residue R)).Separable)
    (ha : f.eval a = 0) (hb : f.eval b = 0) (he : residue R a = residue R b) :
    a = b := by
  by_contra h
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr (show f.IsRoot a from ha)
  rw [hg, eval_mul, eval_sub, eval_X, eval_C] at hb
  obtain ⟨u, hu⟩ := dvd_iff_isRoot.mpr
    (show g.IsRoot b from (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr (Ne.symm h)))
  apply not_isUnit_X_sub_C (residue R b)
  apply hs.squarefree
  refine ⟨u.map (residue R), ?_⟩
  rw [hg, hu, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, he, mul_assoc]

/-- Inertia fixes a root if its defining polynomial has unit leading coefficient and
separable reduction, and the polynomial is fixed by the given automorphism. -/
private lemma fixed_root
    (hi : Function.Injective (algebraMap R L))
    (hint : ∀ x : L, IsIntegral R x → ∃ a : R, algebraMap R L a = x)
    (σ : L →+* L)
    (hσ : ∀ a : R, ∃ b : R, algebraMap R L b = σ (algebraMap R L a) ∧
      residue R b = residue R a)
    (f : R[X]) (x : L) (hu : IsUnit f.leadingCoeff)
    (hs : (f.map (residue R)).Separable)
    (hfix : (f.map (algebraMap R L)).map σ = f.map (algebraMap R L))
    (hx : (f.map (algebraMap R L)).eval x = 0) :
    σ x = x ∧ ∃ a : R, algebraMap R L a = x ∧ f.eval a = 0 := by
  have hx' : aeval x f = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
  have hxint : IsIntegral R x := by
    have hm := (isIntegral_leadingCoeff_smul f x hx').smul (↑hu.unit⁻¹ : R)
    rwa [smul_smul, show (↑hu.unit⁻¹ : R) * f.leadingCoeff = 1 from hu.unit.inv_mul, one_smul] at hm
  obtain ⟨a, rfl⟩ := hint x hxint
  have ha : f.eval a = 0 := hi (by rw [← eval_map_apply, hx, map_zero])
  refine ⟨?_, a, rfl, ha⟩
  obtain ⟨b, hb, he⟩ := hσ a
  have hb' : f.eval b = 0 := by
    apply hi
    rw [← eval_map_apply, hb, ← hfix, eval_map_apply, hx, map_zero, map_zero]
  rw [← hb, roots_equal_of_residue_eq hs hb' ha he]

private noncomputable def yPoly {A : Type*} [CommRing A] (E : WeierstrassCurve A) (x : A) : A[X] :=
  X ^ 2 + C (E.a₁ * x + E.a₃) * X + C (-(x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆))

private lemma map_yPoly {A B : Type*} [CommRing A] [CommRing B] (i : A →+* B)
    (E : WeierstrassCurve A) (x : A) :
    (yPoly E x).map i = yPoly (E.map i) (i x) := by
  simp [yPoly]

/-- At good reduction, first separate the roots giving the x-coordinates, then
the two points above each x-coordinate. -/
private lemma fixed_coordinates
    (hi : Function.Injective (algebraMap R L))
    (hint : ∀ x : L, IsIntegral R x → ∃ a : R, algebraMap R L a = x)
    (σ : L →+* L)
    (hσ : ∀ a : R, ∃ b : R, algebraMap R L b = σ (algebraMap R L a) ∧
      residue R b = residue R a)
    (W : WeierstrassCurve ℤ) {n : ℕ} (ho : Odd n) (hn : IsUnit (n : R))
    (hΔ : IsUnit (W.Δ : R)) (x y : L)
    (hx : ((W.map (Int.castRingHom L)).preΨ' n).eval x = 0)
    (hy : (yPoly (W.map (Int.castRingHom L)) x).eval y = 0) :
    σ x = x ∧ σ y = y := by
  classical
  let E := W.map (Int.castRingHom R)
  let D := E.map (residue R)
  haveI : D.IsElliptic := by
    constructor
    dsimp [D, E]
    rw [WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ]
    exact hΔ.map (residue R)
  have hn' : (n : ResidueField R) ≠ 0 := by
    simpa only [map_natCast] using (residue_ne_zero_iff_isUnit _).mpr hn
  have hfix : (W.map (Int.castRingHom L)).map σ = W.map (Int.castRingHom L) := by
    rw [WeierstrassCurve.map_map]
    exact congrArg W.map (RingHom.ext_int _ _)
  have hE : E.map (algebraMap R L) = W.map (Int.castRingHom L) := by
    unfold E
    rw [WeierstrassCurve.map_map]
    exact congrArg W.map (RingHom.ext_int _ _)
  have hlead : IsUnit (E.preΨ' n).leadingCoeff := by
    rw [E.leadingCoeff_preΨ' hn.ne_zero, if_neg (Nat.not_even_iff_odd.mpr ho)]
    exact hn
  have hsep : ((E.preΨ' n).map (residue R)).Separable := by
    rw [← WeierstrassCurve.map_preΨ']
    exact FLT.EllipticCurve.TorsionProvider.prePsi_separable D hn'
  obtain ⟨hsx, a, ha, hax⟩ := fixed_root hi hint σ hσ (E.preΨ' n) x hlead hsep
    (by rw [← WeierstrassCurve.map_preΨ', hE, ← WeierstrassCurve.map_preΨ', hfix])
    (by rwa [← WeierstrassCurve.map_preΨ', hE])
  refine ⟨hsx, (fixed_root hi hint σ hσ (yPoly E a) y ?_ ?_ ?_ ?_).1⟩
  · have hm : (yPoly E a).Monic := (isMonicOfDegree_add_add_two _ _).monic
    rw [hm.leadingCoeff]
    exact isUnit_one
  · rw [map_yPoly]
    apply fiberPolynomial_separable_of_psiTwoSq_eval_ne_zero D
    apply prePsi_pointwise_coprime D hn'
    dsimp [D]
    rw [WeierstrassCurve.map_preΨ', eval_map_apply, hax, map_zero]
  · rw [map_yPoly, hE, ha, map_yPoly, hfix, hsx]
  · rwa [map_yPoly, hE, ha]

end Roots

/-- Membership of a rational integer in the maximal ideal at q is divisibility by q. -/
private lemma local_unit_iff {q : ℕ} (hq : q.Prime) (z : ℤ) :
    IsUnit (z : hq.toHeightOneSpectrumRingOfIntegersRat.adicCompletionIntegers ℚ) ↔
      ¬ (q : ℤ) ∣ z := by
  let v := hq.toHeightOneSpectrumRingOfIntegersRat
  rw [adicCompletionIntegers.isUnit_iff_valued_eq_one]
  rw [← map_intCast (algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ))]
  rw [algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation',
    valuation_eq_one_iff_notMem]
  change Rat.ringOfIntegersEquiv (z : 𝓞 ℚ) ∉ Ideal.span {(q : ℤ)} ↔ _
  rw [map_intCast, Int.cast_id, Ideal.mem_span_singleton]

lemma integral_discriminant :
    P.freyCurveInt.Δ * 2 ^ 8 = (P.a * P.b * P.c) ^ (2 * P.p) := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  have h : (P.freyCurveInt.Δ : ℚ) = P.freyCurve.Δ := by
    rw [← FreyCurve.map P, WeierstrassCurve.map_Δ]
    rfl
  rw [h, FreyCurve.Δ]
  ring

lemma good_discriminant {q : ℕ} (hq : q.Prime)
    (hg : ¬ (q : ℤ) ∣ P.a * P.b * P.c) : ¬ (q : ℤ) ∣ P.freyCurveInt.Δ := by
  intro hd
  have h := dvd_mul_of_dvd_left hd ((2 : ℤ) ^ 8)
  rw [integral_discriminant, (Nat.prime_iff_prime_int.mp hq).dvd_pow_iff_dvd
    (mul_ne_zero two_ne_zero P.hp0)] at h
  exact hg h

private lemma unit_at_other_prime {q : ℕ} (hq : q.Prime) (hne : q ≠ P.p) :
    IsUnit (P.p : hq.toHeightOneSpectrumRingOfIntegersRat.adicCompletionIntegers ℚ) := by
  have h : ¬ (q : ℤ) ∣ (P.p : ℤ) := by
    rw [Int.ofNat_dvd, Nat.prime_dvd_prime_iff_eq hq P.pp]
    exact hne
  simpa only [Int.cast_natCast] using (local_unit_iff hq P.p).mpr h

private lemma restrict_at (v : HeightOneSpectrum (𝓞 ℚ)) :
    haveI : Fact P.p.Prime := ⟨P.pp⟩
    (P.freyCurve.galoisRep P.p P.hppos).toLocal v =
      (P.freyCurve.galoisRep P.p P.hppos).map (algebraMap ℚ (v.adicCompletion ℚ)) := by
  letI : Fact P.p.Prime := ⟨P.pp⟩
  unfold GaloisRep.toLocal
  exact congrArg (P.freyCurve.galoisRep P.p P.hppos).map (Subsingleton.elim _ _)

section Local

variable (v : HeightOneSpectrum (𝓞 ℚ))

local notation "Kᵥ" => adicCompletion ℚ v
local notation "Lᵥ" => AlgebraicClosure Kᵥ
local notation "Oᵥ" => adicCompletionIntegers ℚ v

private lemma inertia_residue {σ : Field.absoluteGaloisGroup Kᵥ} (hσ : σ ∈ localInertiaGroup v) :
    let R := IntegralClosure Oᵥ Lᵥ
    Function.Injective (algebraMap R Lᵥ) ∧
    (∀ x : Lᵥ, IsIntegral R x → ∃ a : R, algebraMap R Lᵥ a = x) ∧
    ∀ a : R, ∃ b : R, algebraMap R Lᵥ b = σ (algebraMap R Lᵥ a) ∧
      residue R b = residue R a := by
  refine ⟨fun _ _ h ↦ Subtype.ext h, fun x h ↦ ⟨⟨x, isIntegral_trans (R := Oᵥ) x h⟩, rfl⟩, ?_⟩
  intro a
  refine ⟨σ • a, rfl, sub_eq_zero.mp ?_⟩
  rw [← map_sub, residue_eq_zero_iff]
  exact AddSubgroup.mem_inertia.mp hσ a

private lemma inertia_coordinates (W : WeierstrassCurve ℤ) {n : ℕ}
    (ho : Odd n) (hn : IsUnit (n : Oᵥ)) (hΔ : IsUnit (W.Δ : Oᵥ))
    {σ : Field.absoluteGaloisGroup Kᵥ} (hσ : σ ∈ localInertiaGroup v)
    (x y : AlgebraicClosure ℚ)
    (hx : ((W.map (Int.castRingHom (AlgebraicClosure ℚ))).preΨ' n).eval x = 0)
    (hy : (yPoly (W.map (Int.castRingHom (AlgebraicClosure ℚ))) x).eval y = 0) :
    (Field.absoluteGaloisGroup.map (algebraMap ℚ Kᵥ) σ) x = x ∧
    (Field.absoluteGaloisGroup.map (algebraMap ℚ Kᵥ) σ) y = y := by
  let R := IntegralClosure Oᵥ Lᵥ
  let i := AlgebraicClosure.map (algebraMap ℚ Kᵥ)
  obtain ⟨hi, hint, hred⟩ := inertia_residue v hσ
  have hW : (W.map (Int.castRingHom (AlgebraicClosure ℚ))).map i =
      W.map (Int.castRingHom Lᵥ) := by
    rw [WeierstrassCurve.map_map]
    exact congrArg W.map (RingHom.ext_int _ _)
  have hn' : IsUnit (n : R) := by
    simpa only [map_natCast] using hn.map (algebraMap Oᵥ R)
  have hd' : IsUnit (W.Δ : R) := by
    simpa only [map_intCast] using hΔ.map (algebraMap Oᵥ R)
  obtain ⟨h1, h2⟩ := fixed_coordinates hi hint σ.toRingEquiv.toRingHom hred W ho hn' hd'
    (i x) (i y)
    (by rw [← hW, WeierstrassCurve.map_preΨ', eval_map_apply, hx, map_zero])
    (by rw [← hW, ← map_yPoly, eval_map_apply, hy, map_zero])
  exact ⟨i.injective ((Field.absoluteGaloisGroup.lift_map _ σ x).trans h1),
    i.injective ((Field.absoluteGaloisGroup.lift_map _ σ y).trans h2)⟩

end Local

/-- The prime-to-p good reduction case of unramifiedness, via division polynomials. -/
lemma torsion_isUnramified_of_good {q : ℕ} (hq : q.Prime) (hne : q ≠ P.p)
    (hg : ¬ (q : ℤ) ∣ P.a * P.b * P.c) :
    haveI : Fact P.p.Prime := ⟨P.pp⟩
    (P.freyCurve.galoisRep P.p P.hppos).IsUnramifiedAt
      hq.toHeightOneSpectrumRingOfIntegersRat := by
  letI : Fact P.p.Prime := ⟨P.pp⟩
  let v := hq.toHeightOneSpectrumRingOfIntegersRat
  have hp := unit_at_other_prime P hq hne
  have hd := (local_unit_iff hq _).mpr (good_discriminant P hq hg)
  let E := P.freyCurve.map (algebraMap ℚ (AlgebraicClosure ℚ))
  have hE : E = P.freyCurveInt.map (Int.castRingHom (AlgebraicClosure ℚ)) := by
    unfold E
    rw [← FreyCurve.map P, WeierstrassCurve.map_map]
    exact congrArg P.freyCurveInt.map (RingHom.ext_int _ _)
  constructor
  intro σ hσ
  let g := Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ)) σ
  change (P.freyCurve.galoisRep P.p P.hppos).toLocal v σ = 1
  rw [restrict_at P v]
  change P.freyCurve.torsionGaloisLinearMap P.p g = 1
  apply LinearMap.ext
  rintro ⟨pt, ht⟩
  apply Subtype.ext
  rcases pt with _ | ⟨x, y, hxy⟩
  · rfl
  · have hx : (E.ΨSq (P.p : ℤ)).eval x = 0 :=
      (psiSq_eval_eq_zero_iff_nsmul_eq_zero E hxy).mpr
        ((Submodule.mem_torsionBy_iff _ _).mp ht)
    rw [E.ΨSq_ofNat, if_neg (Nat.not_even_iff_odd.mpr P.hp_odd), mul_one, eval_pow,
      pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)] at hx
    have hy : (yPoly E x).eval y = 0 :=
      (equation_iff_eval_fiberPolynomial E x y).mp hxy.1
    rw [hE] at hx hy
    have hfix := inertia_coordinates v P.freyCurveInt P.hp_odd hp hd hσ x y hx hy
    change WeierstrassCurve.Affine.Point.some (g x) (g y) _ =
      WeierstrassCurve.Affine.Point.some x y hxy
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    exact hfix

section Models

open WeierstrassCurve

variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] [CharZero K]

local notation "vR" => IsDiscreteValuationRing.maximalIdeal R
local notation "Eₖ" => P.freyCurve.map (algebraMap ℚ K)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private lemma model_eq :
    Eₖ = (P.freyCurveInt.map (Int.castRingHom R)).map (algebraMap R K) := by
  rw [← FreyCurve.map P, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  exact congrArg P.freyCurveInt.map (RingHom.ext_int _ _)

/-- A unit discriminant already maximises the multiplicative valuation. -/
private lemma good_model (hd : IsUnit (P.freyCurveInt.Δ : R)) :
    HasGoodReduction R Eₖ := by
  haveI : WeierstrassCurve.IsIntegral R Eₖ := ⟨⟨_, model_eq P R K⟩⟩
  have hv : valuation K vR (Eₖ).Δ = 1 := by
    rw [model_eq P R K, map_Δ, map_Δ, valuation_eq_one_iff_notMem]
    exact fun h ↦ (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp h)) hd
  suffices hm : IsMinimal R Eₖ from ⟨hv⟩
  refine ⟨⟨by simpa using ‹WeierstrassCurve.IsIntegral R Eₖ›, ?_⟩⟩
  intro C hC _
  simp only [one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral R Eₖ, hv]
  exact (valuation_Δ_aux R (C • Eₖ)).property

end Models

/-- Reduction at the place used by the definition of flatness. -/
lemma good_reduction {q : ℕ} (hq : q.Prime) (hg : ¬ (q : ℤ) ∣ P.a * P.b * P.c) :
    let v := hq.toHeightOneSpectrumRingOfIntegersRat
    (P.freyCurve.map (algebraMap ℚ (v.adicCompletion ℚ))).HasGoodReduction
      (v.adicCompletionIntegers ℚ) :=
  good_model P _ _ ((local_unit_iff hq _).mpr (good_discriminant P hq hg))

section Character

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

local notation "Γ" => Field.absoluteGaloisGroup ℚ_[2]

/-- A sign acting on a surjective quotient is automatically multiplicative and
continuous. Its kernel contains the open kernel of the original representation. -/
private lemma sign_character (ρ : GaloisRep ℚ_[2] (ZMod p) V)
    (hop : IsOpen (ρ.ker : Set Γ)) (I : Subgroup Γ)
    (π : V →ₗ[ZMod p] ZMod p) (hπ : Function.Surjective π)
    (h : ∀ g : Γ, ∃ s : ℤ, s * s = 1 ∧ (g ∈ I → s = 1) ∧
      ∀ x : V, π (ρ g x) = s * π x) :
    ∃ δ : GaloisRep ℚ_[2] (ZMod p) (ZMod p), ∀ g : Γ, ∀ x : V,
      π (ρ g x) = δ g (π x) ∧ I ≤ δ.ker ∧ ∀ g : Γ, δ g * δ g = 1 := by
  choose s hs hI he using h
  let D (g : Γ) := (s g : ZMod p) • (1 : Module.End (ZMod p) (ZMod p))
  have hD (g : Γ) (x : V) : D g (π x) = π (ρ g x) := (he g x).symm
  let d : Γ →* Module.End (ZMod p) (ZMod p) :=
    { toFun := D
      map_one' := by
        apply LinearMap.ext
        intro a
        obtain ⟨x, rfl⟩ := hπ a
        rw [hD, map_one]
        rfl
      map_mul' := by
        intro g g'
        apply LinearMap.ext
        intro a
        obtain ⟨x, rfl⟩ := hπ a
        rw [Module.End.mul_apply, hD, hD, hD, map_mul]
        rfl }
  have hker : ρ.ker ≤ d.ker := by
    intro g hg
    change ρ g = 1 at hg
    change D g = 1
    apply LinearMap.ext
    intro a
    obtain ⟨x, rfl⟩ := hπ a
    rw [hD, hg]
    rfl
  letI := moduleTopology (ZMod p) (Module.End (ZMod p) (ZMod p))
  letI : ContinuousMul (Module.End (ZMod p) (ZMod p)) :=
    ⟨IsModuleTopology.continuous_mul_of_finite (ZMod p) _⟩
  let δ : GaloisRep ℚ_[2] (ZMod p) (ZMod p) :=
    ⟨d, MonoidHom.continuous_of_isOpen_ker (Subgroup.isOpen_mono hker hop)⟩
  refine ⟨δ, fun g x ↦ ⟨(hD g x).symm, ?_, ?_⟩⟩
  · intro a ha
    change D a = 1
    simp [D, hI a ha]
  · intro a
    change D a * D a = 1
    apply LinearMap.ext
    intro x
    change (s a : ZMod p) * (s a * x) = x
    rw [← mul_assoc, ← Int.cast_mul, hs, Int.cast_one, one_mul]

end Character

section Flat

open TensorProduct IsDedekindDomain
open scoped NumberField

variable {V : Type} [AddCommGroup V] (v : HeightOneSpectrum (𝓞 ℚ))

local notation "Kᵥ" => HeightOneSpectrum.adicCompletion ℚ v
local notation "Oᵥ" => HeightOneSpectrum.adicCompletionIntegers ℚ v

/-- The trivial group scheme supplies a model for a zero representation. -/
private lemma flat_zero {A : Type} [CommRing A] [TopologicalSpace A] [Module A V]
    [Subsingleton V] (ρ : GaloisRep ℚ A V) : ρ.HasFlatProlongationAt v := by
  let e := Algebra.TensorProduct.rid Oᵥ Kᵥ Kᵥ
  haveI : Subsingleton (Kᵥ ⊗[Oᵥ] Oᵥ →ₐ[Kᵥ] AlgebraicClosure Kᵥ) := by
    refine ⟨fun f g ↦ AlgHom.ext fun x ↦ ?_⟩
    obtain ⟨a, rfl⟩ := e.symm.surjective x
    have h : e.symm a = algebraMap Kᵥ (Kᵥ ⊗[Oᵥ] Oᵥ) a := by
      simpa using e.symm.commutes a
    rw [h, f.commutes, g.commutes]
  haveI : Subsingleton (ρ.toLocal v).Space := ‹Subsingleton V›
  refine ⟨Oᵥ, inferInstance, inferInstance, inferInstance, inferInstance,
    Algebra.Etale.of_equiv e.symm, ?_, ?_⟩
  · exact { toFun := fun _ ↦ 0
            map_zero' := rfl
            map_add' := fun _ _ ↦ (zero_add _).symm
            map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }
  · exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
  [Module.Finite (ZMod p) V] [Module.Free (ZMod p) V]

/-- For field coefficients it suffices to construct the finite flat model once,
before changing coefficients to each open quotient. -/
lemma flat_of_prolongation (ρ : GaloisRep ℚ (ZMod p) V)
    (h : ρ.HasFlatProlongationAt v) : ρ.IsFlatAt v := by
  constructor
  intro I _
  rcases IsSimpleOrder.eq_bot_or_eq_top I with rfl | rfl
  · let B := ZMod p ⧸ (⊥ : Ideal (ZMod p))
    let e : V ≃ₗ[ZMod p] B ⊗[ZMod p] V :=
      (TensorProduct.lid (ZMod p) V).symm.trans
        (TensorProduct.congr (AlgEquiv.quotientBot (ZMod p) (ZMod p)).symm.toLinearEquiv
          (LinearEquiv.refl (ZMod p) V))
    have he (x : V) : e x = (1 : B) ⊗ₜ[ZMod p] x := by
      simp [e]
    let F : (ρ.toLocal v).Space →+[Field.absoluteGaloisGroup Kᵥ]
        ((ρ.baseChange B).toLocal v).Space :=
      { toFun := e
        map_zero' := e.map_zero
        map_add' := e.map_add
        map_smul' := by
          intro g x
          change e (ρ.toLocal v g x) = (ρ.toLocal v).baseChange B g (e x)
          rw [he, he, GaloisRep.baseChange_tmul] }
    obtain ⟨G, c, H, fl, fin, et, f, hf⟩ := h
    refine ⟨G, c, H, fl, fin, et, F.comp f, ?_⟩
    exact (show Function.Bijective F from e.bijective).comp hf
  · let B := ZMod p ⧸ (⊤ : Ideal (ZMod p))
    haveI : Subsingleton (B ⊗[ZMod p] V) := by
      have hz (x : B ⊗[ZMod p] V) : x = 0 := by
        rw [← one_smul B x, Subsingleton.elim (1 : B) 0, zero_smul]
      exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
    exact flat_zero v _

end Flat

section Comparison

open WeierstrassCurve

/-- Restricting the global representation to a completion agrees with forming
torsion there. The chosen embedding is the one used by the FLT restriction map. -/
lemma torsion_comparison (K : Type) [Field K] [CharZero K]
    [DecidableEq K] [DecidableEq (AlgebraicClosure K)] (i : ℚ →+* K) :
    haveI : Fact P.p.Prime := ⟨P.pp⟩
    ∃ e : P.freyCurve.AbsoluteTorsion P.p ≃+ (P.freyCurve.map i).AbsoluteTorsion P.p,
      ∀ (g : Field.absoluteGaloisGroup K) x,
        e ((P.freyCurve.galoisRep P.p P.hppos).map i g x) =
        (P.freyCurve.map i).galoisRep P.p P.hppos g (e x) := by
  letI : Fact P.p.Prime := ⟨P.pp⟩
  letI : Algebra ℚ (AlgebraicClosure K) :=
    ((algebraMap K (AlgebraicClosure K)).comp i).toAlgebra
  let j := (AlgebraicClosure.map i).toRatAlgHom
  let E := P.freyCurve
  let F := E.map i
  let f := WeierstrassCurve.Points.map E j
  let φ : E.AbsoluteTorsion P.p →+ F.AbsoluteTorsion P.p :=
    { toFun := fun x ↦ ⟨f x.1, by
        rw [Submodule.mem_torsionBy_iff]
        have hx := (Submodule.mem_torsionBy_iff _ _).mp x.2
        exact (f.map_zsmul (P.p : ℤ) x.1).symm.trans
          ((congrArg f hx).trans f.map_zero)⟩
      map_zero' := Subtype.ext f.map_zero
      map_add' := fun x y ↦ Subtype.ext (f.map_add _ _) }
  have hi : Function.Injective φ := by
    intro x y h
    exact Subtype.ext (Affine.Point.map_injective (W' := E) j (congrArg Subtype.val h))
  haveI : Finite (F.AbsoluteTorsion P.p) :=
    (F.map (algebraMap K (AlgebraicClosure K))).n_torsion_finite P.hppos
  have hb : Function.Bijective φ := by
    apply hi.bijective_of_nat_card_le
    unfold AbsoluteTorsion
    rw [n_torsion_card _ (by exact_mod_cast P.hp0 : (P.p : AlgebraicClosure K) ≠ 0),
      n_torsion_card _ (by exact_mod_cast P.hp0 : (P.p : AlgebraicClosure ℚ) ≠ 0)]
  refine ⟨AddEquiv.ofBijective φ hb, ?_⟩
  intro g x
  apply Subtype.ext
  rcases x with ⟨_ | ⟨a, b, hab⟩, _⟩
  · rfl
  · change Affine.Point.some (j (Field.absoluteGaloisGroup.map i g a))
      (j (Field.absoluteGaloisGroup.map i g b)) _ =
      Affine.Point.some (g (j a)) (g (j b)) _
    rw [Affine.Point.some.injEq]
    exact ⟨Field.absoluteGaloisGroup.lift_map i g a, Field.absoluteGaloisGroup.lift_map i g b⟩

end Comparison

section Transport

open TensorProduct

variable {p : ℕ} [Fact p.Prime] {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod p) V] [Module (ZMod p) W]

variable (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => adicCompletion ℚ v
local notation "Oᵥ" => adicCompletionIntegers ℚ v

/-- The same Hopf algebra data as in the global flatness definition, for a
representation already defined over the completion. -/
def HasLocalFlatModel (τ : GaloisRep Kᵥ (ZMod p) W) : Prop :=
  ∃ (G : Type) (_ : CommRing G) (_ : HopfAlgebra Oᵥ G)
    (_ : Module.Flat Oᵥ G) (_ : Module.Finite Oᵥ G) (_ : Algebra.Etale Kᵥ (Kᵥ ⊗[Oᵥ] G))
    (f : Additive (Kᵥ ⊗[Oᵥ] G →ₐ[Kᵥ] AlgebraicClosure Kᵥ) →+[Field.absoluteGaloisGroup Kᵥ] τ.Space),
    Function.Bijective f

private lemma pull_model {ρ : GaloisRep ℚ (ZMod p) V} {τ : GaloisRep Kᵥ (ZMod p) W}
    (e : V ≃+ W) (he : ∀ g x, e (ρ.toLocal v g x) = τ g (e x))
    (h : HasLocalFlatModel v τ) : ρ.HasFlatProlongationAt v := by
  let F : τ.Space →+[Field.absoluteGaloisGroup Kᵥ] (ρ.toLocal v).Space :=
    { toFun := e.symm
      map_zero' := e.symm.map_zero
      map_add' := e.symm.map_add
      map_smul' := by
        intro g x
        change e.symm (τ g x) = ρ.toLocal v g (e.symm x)
        apply e.injective
        rw [he, e.apply_symm_apply, e.apply_symm_apply] }
  obtain ⟨G, c, H, fl, fin, et, f, hf⟩ := h
  refine ⟨G, c, H, fl, fin, et, F.comp f, ?_⟩
  exact (show Function.Bijective F from e.symm.bijective).comp hf

private lemma comparison_at [DecidableEq Kᵥ] [DecidableEq (AlgebraicClosure Kᵥ)] :
    haveI : Fact P.p.Prime := ⟨P.pp⟩
    let E := P.freyCurve.map (algebraMap ℚ Kᵥ)
    ∃ e : P.freyCurve.AbsoluteTorsion P.p ≃+ E.AbsoluteTorsion P.p,
      ∀ (g : Field.absoluteGaloisGroup Kᵥ) x,
        e ((P.freyCurve.galoisRep P.p P.hppos).toLocal v g x) =
        E.galoisRep P.p P.hppos g (e x) := by
  letI : Fact P.p.Prime := ⟨P.pp⟩
  rw [restrict_at P v]
  exact torsion_comparison P Kᵥ (algebraMap ℚ Kᵥ)

end Transport

namespace IntegralPoints

open TensorProduct
open scoped nonZeroDivisors

variable {R K L X Y A B ι : Type} [CommRing R] [Field K] [Field L] [Algebra K L]

/-- Descent of relations. Normalise one coefficient to 1 and subtract the
conjugate relation. Induction on the remaining support forces all ratios into K. -/
private lemma independent [IsGalois K L] (f : ι → X → L)
    (h : LinearIndependent K f)
    (he : ∀ g : L ≃ₐ[K] L, ∀ x, ∃ y, ∀ i, f i x = g (f i y)) :
    LinearIndependent L f := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro c hc
    rw [Finset.sum_insert ha] at hc
    by_cases hca : c a = 0
    · rw [hca, zero_smul, zero_add] at hc
      exact fun j hj ↦ (Finset.mem_insert.mp hj).elim (fun e ↦ e.symm ▸ hca) (ih c hc j)
    let d (i : ι) := (c a)⁻¹ * c i
    have hd : f a + ∑ i ∈ s, d i • f i = 0 := by
      have H := congrArg (fun z : X → L ↦ (c a)⁻¹ • z) hc
      simpa only [smul_add, Finset.smul_sum, smul_smul, inv_mul_cancel₀ hca,
        one_smul, smul_zero, d] using H
    have hd' (x : X) : f a x + ∑ i ∈ s, d i * f i x = 0 := by
      simpa using congrFun hd x
    have hf (i : ι) (hi : i ∈ s) : ∃ k : K, algebraMap K L k = d i := by
      apply IntermediateField.mem_bot.mp
      apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
      intro g
      apply sub_eq_zero.mp
      refine ih (fun j ↦ g (d j) - d j) ?_ i hi
      funext x
      obtain ⟨y, hy⟩ := he g x
      have H := congrArg g (hd' y)
      simp only [map_add, map_sum, map_mul, ← hy, map_zero] at H
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        Pi.zero_apply, sub_eq_zero]
      exact add_left_cancel (H.trans (hd' x).symm)
    choose! k hk using hf
    let b (i : ι) : K := if i = a then 1 else k i
    have H : ∑ i ∈ insert a s, b i • f i = 0 := by
      rw [Finset.sum_insert ha, show b a = 1 from if_pos rfl, one_smul]
      refine Eq.trans (congrArg (f a + ·) (Finset.sum_congr rfl ?_)) hd
      intro i hi
      rw [show b i = k i from if_neg (by rintro rfl; contradiction),
        ← hk i hi, algebraMap_smul]
    have hh := linearIndependent_iff'.mp h _ _ H a (Finset.mem_insert_self _ _)
    exact False.elim (one_ne_zero (α := K) ((show b a = 1 from if_pos rfl).symm.trans hh))

variable [Algebra R L] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

noncomputable abbrev pair (f : A →ₐ[R] L) (g : B →ₐ[R] L) :
    A ⊗[R] B →ₐ[R] L := Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)

private lemma expand [Fintype ι] (b : Module.Basis ι R A) (t : A ⊗[R] B) :
    ∃ c : ι → B, t = ∑ i, b i ⊗ₜ[R] c i := by
  induction t with
  | zero => exact ⟨fun _ ↦ 0, by simp⟩
  | add x y hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨fun i ↦ c i + d i, by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
  | tmul a y =>
    refine ⟨fun i ↦ b.repr a i • y, ?_⟩
    conv_lhs => rw [← b.sum_repr a, TensorProduct.sum_tmul]
    simp only [TensorProduct.smul_tmul]

/-- Geometric evaluations detect equality also in the second and third tensor powers. -/
private lemma tensor_ext [Fintype ι] (b : Module.Basis ι R A) (e : X → A →ₐ[R] L)
    (hb : LinearIndependent L (fun i x ↦ e x (b i)))
    (u : Y → B →ₐ[R] L) (hu : ∀ a c, (∀ y, u y a = u y c) → a = c)
    (a c : A ⊗[R] B) (h : ∀ x y, pair (e x) (u y) a = pair (e x) (u y) c) : a = c := by
  obtain ⟨d, hd⟩ := expand b (a - c)
  have hz (y : Y) (i : ι) : u y (d i) = 0 := by
    apply Fintype.linearIndependent_iff.mp hb (fun j ↦ u y (d j)) _ i
    funext x
    have H := congrArg (pair (e x) (u y)) hd.symm
    simp only [map_sub, h, sub_self, map_sum, pair, Algebra.TensorProduct.lift_tmul] at H
    simpa [mul_comm] using H
  have h0 (i : ι) : d i = 0 := hu _ _ (fun y ↦ by rw [hz, map_zero])
  exact sub_eq_zero.mp (hd.trans (by simp [h0]))

variable [AddCommGroup X]

/-- The Hopf identities follow from the ordinary group laws on the points. -/
private noncomputable abbrev make_hopf [Fintype ι] (b : Module.Basis ι R A) (e : X → A →ₐ[R] L)
    (hb : LinearIndependent L (fun i x ↦ e x (b i)))
    (he : ∀ a c, (∀ x, e x a = e x c) → a = c)
    (D : A →ₐ[R] A ⊗[R] A) (ε : A →ₐ[R] R) (S : A →ₐ[R] A)
    (hD : ∀ x y a, pair (e x) (e y) (D a) = e (x + y) a)
    (hε : ∀ a, algebraMap R L (ε a) = e 0 a)
    (hS : ∀ x a, e x (S a) = e (-x) a) :
    HopfAlgebra R A := by
  let e₂ (w : X × X) := pair (e w.1) (e w.2)
  have he₂ (a c : A ⊗[R] A) (h : ∀ w, e₂ w a = e₂ w c) : a = c :=
    tensor_ext b e hb e he a c (fun x y ↦ h (x,y))
  letI : Bialgebra R A := by
    refine Bialgebra.ofAlgHom D ε ?_ ?_ ?_
    · apply AlgHom.ext
      intro a
      apply tensor_ext b e hb e₂ he₂
      rintro x ⟨y,z⟩
      let φ := pair (e x) (pair (e y) (e z))
      let α := (Algebra.TensorProduct.assoc R R R A A A).toAlgHom
      have h₁ : (φ.comp α).comp (Algebra.TensorProduct.map D (.id R A)) =
          pair (e (x + y)) (e z) := by
        apply Algebra.TensorProduct.ext'
        intro c d
        change φ (α (D c ⊗ₜ[R] d)) = e (x + y) c * e z d
        rw [← hD]
        induction D c with
        | zero => simp
        | add _ _ hi hj => rw [TensorProduct.add_tmul, map_add, map_add, hi, hj, map_add, add_mul]
        | tmul u v => exact (mul_assoc (e x u) (e y v) (e z d)).symm
      have h₂ : φ.comp (Algebra.TensorProduct.map (.id R A) D) =
          pair (e x) (e (y + z)) := by
        apply Algebra.TensorProduct.ext'
        intro c d
        exact congrArg (e x c * ·) (hD y z d)
      exact (DFunLike.congr_fun h₁ (D a)).trans ((hD _ _ _).trans
        ((congrArg (fun t ↦ e t a) (add_assoc x y z)).trans
          ((hD _ _ _).symm.trans (DFunLike.congr_fun h₂ (D a)).symm)))
    · apply AlgHom.ext
      intro a
      apply (Algebra.TensorProduct.lid R A).injective
      apply he
      intro x
      have h : ((e x).comp (Algebra.TensorProduct.lid R A).toAlgHom).comp
          (Algebra.TensorProduct.map ε (.id R A)) = pair (e 0) (e x) := by
        apply Algebra.TensorProduct.ext'
        intro c d
        change e x (ε c • d) = e 0 c * e x d
        rw [map_smul, Algebra.smul_def, hε]
      exact (DFunLike.congr_fun h (D a)).trans ((hD _ _ _).trans
        (by simp))
    · apply AlgHom.ext
      intro a
      apply (Algebra.TensorProduct.rid R R A).injective
      apply he
      intro x
      have h : ((e x).comp (Algebra.TensorProduct.rid R R A).toAlgHom).comp
          (Algebra.TensorProduct.map (.id R A) ε) = pair (e x) (e 0) := by
        apply Algebra.TensorProduct.ext'
        intro c d
        change e x (ε d • c) = e x c * e 0 d
        rw [map_smul, Algebra.smul_def, hε, mul_comm]
      exact (DFunLike.congr_fun h (D a)).trans ((hD _ _ _).trans
        (by simp))
  have inv (f g : A →ₐ[R] A) (u v : X → X)
      (hf : ∀ x a, e x (f a) = e (u x) a) (hg : ∀ x a, e x (g a) = e (v x) a)
      (h : ∀ x, u x + v x = 0) :
      (Algebra.TensorProduct.lift f g (fun _ _ ↦ .all _ _)).comp D =
        (Algebra.ofId R A).comp ε := by
    apply AlgHom.ext
    intro a
    apply he
    intro x
    have hh : (e x).comp (Algebra.TensorProduct.lift f g (fun _ _ ↦ .all _ _)) =
        pair (e (u x)) (e (v x)) := by
      apply Algebra.TensorProduct.ext'
      intro c d
      change e x (f c * g d) = e (u x) c * e (v x) d
      rw [map_mul, hf, hg]
    change e x _ = e x (algebraMap R A (ε a))
    rw [AlgHom.commutes, hε]
    exact (DFunLike.congr_fun hh (D a)).trans ((hD _ _ _).trans (by rw [h]))
  exact HopfAlgebra.ofAlgHom S
    (inv S (.id R A) Neg.neg id hS (fun _ _ ↦ rfl) neg_add_cancel)
    (inv (.id R A) S id Neg.neg (fun _ _ ↦ rfl) hS add_neg_cancel)

section Generic

variable [Algebra R K] [IsScalarTower R K L]

private noncomputable abbrev point (e : A →ₐ[R] L) : K ⊗[R] A →ₐ[K] L :=
  Algebra.TensorProduct.lift (Algebra.ofId K L) e (fun _ _ ↦ Commute.all _ _)

private lemma pt_tmul (e : A →ₐ[R] L) (k : K) (a : A) :
    point e (k ⊗ₜ[R] a) = algebraMap K L k * e a := rfl

attribute [local instance] IsArtinianRing.fieldOfSubtypeIsMaximal in
private lemma generic_etale [CharZero K] [Algebra K B] [Module.Finite K B] [IsReduced B] :
    Algebra.Etale K B := by
  haveI : IsArtinianRing B := .of_finite K B
  apply (Algebra.Etale.iff_exists_algEquiv_prod K B).mpr
  exact ⟨_, inferInstance, _, _, _, (IsArtinianRing.equivPi B).restrictScalars K,
    fun i ↦ ⟨inferInstance, inferInstance⟩⟩

omit [AddCommGroup X] in
private lemma generic_points [CharZero K] [Fintype ι] [Finite X] (b : Module.Basis ι R A)
    (e : X → A →ₐ[R] L) (hb : LinearIndependent L (fun i x ↦ e x (b i)))
    (hs : ∀ x y, (∀ a, e x a = e y a) → x = y) :
    Algebra.Etale K (K ⊗[R] A) ∧ Function.Bijective (fun x ↦ point (K := K) (e x)) := by
  classical
  letI := Fintype.ofFinite X
  let B' := K ⊗[R] A
  let b' := b.baseChange K
  haveI : Module.Finite K B' := Module.Finite.of_basis b'
  let u : B' →ₐ[K] X → L := AlgHom.pi fun x ↦ point (e x)
  have hu : Function.Injective u := by
    apply (injective_iff_map_eq_zero u).mpr
    intro a ha
    have hi (i : ι) : algebraMap K L (b'.repr a i) = 0 := by
      apply Fintype.linearIndependent_iff.mp hb (fun j ↦ algebraMap K L (b'.repr a j)) _ i
      funext x
      have ht : point (K := K) (e x) a = 0 := congrFun ha x
      rw [← b'.sum_repr a, map_sum] at ht
      simp only [map_smul, b', Module.Basis.baseChange_apply, pt_tmul, map_one, one_mul] at ht
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      simpa only [Algebra.smul_def] using ht
    have hz (i : ι) : b'.repr a i = 0 := (algebraMap K L).injective
      ((hi i).trans (map_zero _).symm)
    exact b'.repr.injective (by ext i; simp [hz])
  haveI : IsReduced B' := isReduced_of_injective u hu
  refine ⟨generic_etale (K := K) (B := B'), Function.Injective.bijective_of_nat_card_le ?_ ?_⟩
  · intro x y h
    apply hs
    intro a
    simpa only [pt_tmul, map_one, one_mul] using DFunLike.congr_fun h (1 ⊗ₜ[R] a)
  · refine (card_algHom_le_finrank K B' L).trans ?_
    rw [Module.finrank_eq_card_basis b', Nat.card_eq_fintype_card]
    simpa only [Module.finrank_pi] using hb.fintype_card_le_finrank

private lemma pt_add {A : Type} [CommRing A] [Bialgebra R A] (e : X → A →ₐ[R] L)
    (hD : ∀ x y a, pair (e x) (e y) (Bialgebra.comulAlgHom R A a) = e (x + y) a)
    (x y : X) : point (K := K) (e (x + y)) = point (e x) * point (e y) := by
  apply Algebra.TensorProduct.ext'
  intro k a
  let f := Algebra.TensorProduct.lift (point (K := K) (e x)) (point (K := K) (e y))
    (fun _ _ ↦ Commute.all _ _)
  let T := Algebra.TensorProduct.tensorTensorTensorComm R K R K K K A A
  change algebraMap K L k * e (x + y) a =
    f (T (Bialgebra.comulAlgHom K K k ⊗ₜ[R] Bialgebra.comulAlgHom R A a))
  rw [← hD]
  have h : Bialgebra.comulAlgHom K K k = k ⊗ₜ[K] (1 : K) := by
    exact (Bialgebra.comul_algebraMap (R := K) (A := K) k)
  rw [h]
  induction Bialgebra.comulAlgHom R A a with
  | zero => simp
  | add _ _ hi hj => rw [map_add, mul_add, hi, hj, TensorProduct.tmul_add, map_add, map_add]
  | tmul u v =>
    change algebraMap K L k * (e x u * e y v) =
      (algebraMap K L k * e x u) * (algebraMap K L 1 * e y v)
    rw [map_one, one_mul, mul_assoc]

private lemma pt_action (g : L ≃ₐ[K] L) (e f : A →ₐ[R] L)
    (h : ∀ a, f a = g (e a)) : point f = g • point (K := K) e := by
  apply Algebra.TensorProduct.ext'
  intro k a
  change algebraMap K L k * f a = g (algebraMap K L k * e a)
  rw [map_mul, g.commutes, h]

end Generic

private lemma lift_range {L : Type} [CommRing L] [Algebra R L] (u : B →ₐ[R] L) (hu : Function.Injective u)
    (f : A →ₐ[R] L) (h : ∀ a, f a ∈ u.range) :
    ∃ d : A →ₐ[R] B, ∀ a, u (d a) = f a := by
  let i := AlgEquiv.ofInjective u hu
  let g := f.codRestrict u.range h
  exact ⟨i.symm.toAlgHom.comp g, fun a ↦ congrArg Subtype.val (i.apply_symm_apply (g a))⟩

noncomputable abbrev ev (H : Subalgebra R (X → L)) (x : X) : H →ₐ[R] L :=
  (Pi.evalAlgHom R (fun _ ↦ L) x).comp H.val

/-- The algebra of finite sums of products f(x)g(y) with both factors in H. -/
noncomputable def products (H : Subalgebra R (X → L)) : Subalgebra R (X × X → L) :=
  (AlgHom.pi fun w : X × X ↦ pair (ev H w.1) (ev H w.2)).range

omit [AddCommGroup X] in
private lemma product_mem {H : Subalgebra R (X → L)} {f g : X → L}
    (hf : f ∈ H) (hg : g ∈ H) :
    (fun w : X × X ↦ f w.1 * g w.2) ∈ products H :=
  ⟨(⟨f, hf⟩ : H) ⊗ₜ[R] (⟨g, hg⟩ : H), rfl⟩

omit [AddCommGroup X] in
private lemma integral_fun [Finite X] {f : X → L} (h : ∀ x, IsIntegral R (f x)) :
    IsIntegral R f := by
  classical
  letI := Fintype.ofFinite X
  choose p hm hp using h
  refine ⟨∏ i, p i, monic_prod_of_monic _ _ (fun i _ ↦ hm i), ?_⟩
  funext i
  change Pi.evalAlgHom R (fun _ : X ↦ L) i (aeval f (∏ j, p j)) = 0
  rw [← aeval_algHom_apply, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hp i)

private lemma maps_exist [Fintype ι] (H : Subalgebra R (X → L)) (b : Module.Basis ι R H)
    (hb : LinearIndependent L (fun i x ↦ ev H x (b i)))
    (hε : ∀ f : H, ∃ r : R, algebraMap R L r = f.val 0)
    (hi : Function.Injective (algebraMap R L))
    (hn : ∀ f : H, (fun x ↦ f.val (-x)) ∈ H)
    (hd : ∀ f : H, (fun w : X × X ↦ f.val (w.1 + w.2)) ∈ products H) :
    ∃ (D : H →ₐ[R] H ⊗[R] H) (ε : H →ₐ[R] R) (S : H →ₐ[R] H),
      (∀ x y a, pair (ev H x) (ev H y) (D a) = ev H (x + y) a) ∧
      (∀ a, algebraMap R L (ε a) = ev H 0 a) ∧ (∀ x a, ev H x (S a) = ev H (-x) a) := by
  obtain ⟨ε, hε'⟩ := lift_range (Algebra.ofId R L) hi (ev H 0) hε
  let S := (AlgHom.pi fun x : X ↦ ev H (-x)).codRestrict H hn
  let u := AlgHom.pi fun w : X × X ↦ pair (ev H w.1) (ev H w.2)
  have hu : Function.Injective u := by
    intro a c h
    apply tensor_ext b (ev H) hb (ev H) (fun _ _ h ↦ Subtype.ext (funext h))
    exact fun x y ↦ congrFun h (x,y)
  obtain ⟨D, hD⟩ := lift_range u hu (AlgHom.pi fun w : X × X ↦ ev H (w.1 + w.2)) hd
  exact ⟨D, ε, S, fun x y a ↦ congrFun (hD a) (x,y), hε', fun _ _ ↦ rfl⟩

/-- Coordinates sufficient for a finite flat model. Addition must be expressible
integrally as sums of products in the two variables. -/
def IntegralCoordinates (R : Type) [CommRing R] [Algebra R L]
    (τ : (L ≃ₐ[K] L) → X → X) : Prop :=
  ∃ s : Set (X → L), s.Finite ∧
    (∀ x y, (∀ f ∈ s, f x = f y) → x = y) ∧
    ∀ f ∈ s, (∀ x, IsIntegral R (f x)) ∧ (∀ g x, f (τ g x) = g (f x)) ∧
      (fun x ↦ f (-x)) ∈ Algebra.adjoin R s ∧
      (fun w : X × X ↦ f (w.1 + w.2)) ∈ products (Algebra.adjoin R s)

variable [Algebra R K] [IsScalarTower R K L] [IsDomain R] [IsFractionRing R K]
    [IsDiscreteValuationRing R] [CharZero K] [IsGalois K L] [Finite X]

set_option maxHeartbeats 800000 in
private lemma realise (τ : (L ≃ₐ[K] L) → X → X)
    (hzero : ∀ g, τ g 0 = 0) (hsur : ∀ g, Function.Surjective (τ g))
    (hc : IntegralCoordinates R τ) :
    ∃ (H : Type) (_ : CommRing H) (_ : HopfAlgebra R H)
      (_ : Module.Flat R H) (_ : Module.Finite R H) (_ : Algebra.Etale K (K ⊗[R] H))
      (f : X → (K ⊗[R] H →ₐ[K] L)), Function.Bijective f ∧
      (∀ x y, f (x + y) = f x * f y) ∧ ∀ g x, f (τ g x) = g • f x := by
  classical
  obtain ⟨s, hs, hsep, h⟩ := hc
  let H := Algebra.adjoin R s
  haveI : Module.Finite R H := Algebra.finite_adjoin_of_finite_of_isIntegral hs
    (fun f hf ↦ integral_fun (h f hf).1)
  have hi : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  haveI : Module.IsTorsionFree R L := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  haveI : Module.Free R H := Module.free_of_finite_type_torsion_free'
  have hact (g : L ≃ₐ[K] L) (x : X) (f : H) : ev H (τ g x) f = g (ev H x f) := by
    obtain ⟨a, ha⟩ := f
    change a (τ g x) = g (a x)
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact (h a ha).2.1 g x
    | algebraMap r =>
      change algebraMap R L r = g (algebraMap R L r)
      rw [IsScalarTower.algebraMap_apply R K L, g.commutes]
    | add _ _ _ _ i j => rw [Pi.add_apply, Pi.add_apply, i, j, map_add]
    | mul _ _ _ _ i j => rw [Pi.mul_apply, Pi.mul_apply, i, j, map_mul]
  let b := Module.Free.chooseBasis R H
  have hb : LinearIndependent L (fun i x ↦ ev H x (b i)) := by
    apply independent (K := K)
    · exact (b.linearIndependent.map' H.val.toLinearMap
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).localization K R⁰
    intro g x
    obtain ⟨y, rfl⟩ := hsur g x
    exact ⟨y, fun i ↦ hact g y (b i)⟩
  have hε (f : H) : ∃ r : R, algebraMap R L r = f.val 0 := by
    obtain ⟨k, hk⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (f.val 0)).mpr
      (fun g ↦ (hact g 0 f).symm.trans (by rw [hzero]; rfl))
    have hint : IsIntegral R (algebraMap K L k) := by
      rw [hk]
      exact (IsIntegral.of_finite R f).map (ev H 0)
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algebraMap_iff (algebraMap K L).injective).mp hint)
    exact ⟨r, by rw [IsScalarTower.algebraMap_apply R K, hr, hk]⟩
  let n : (X → L) →ₐ[R] X → L := AlgHom.pi fun x ↦ Pi.evalAlgHom R _ (-x)
  let d : (X → L) →ₐ[R] X × X → L := AlgHom.pi fun w ↦ Pi.evalAlgHom R _ (w.1 + w.2)
  have hn : H ≤ H.comap n := Algebra.adjoin_le (fun f hf ↦ (h f hf).2.2.1)
  have hd : H ≤ (products H).comap d := Algebra.adjoin_le (fun f hf ↦ (h f hf).2.2.2)
  obtain ⟨D, ε, S, hD, hε', hS⟩ := maps_exist H b hb hε hi
    (fun f ↦ hn f.property) (fun f ↦ hd f.property)
  have he (a c : H) (h : ∀ x, ev H x a = ev H x c) : a = c := Subtype.ext (funext h)
  have hs' (x y : X) (h : ∀ a, ev H x a = ev H y a) : x = y :=
    hsep x y (fun f hf ↦ h ⟨f, Algebra.subset_adjoin hf⟩)
  obtain ⟨et, bij⟩ := generic_points (K := K) b (ev H) hb hs'
  letI : HopfAlgebra R H := make_hopf b (ev H) hb he D ε S hD hε' hS
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, et,
    fun x ↦ point (ev H x), bij, pt_add (ev H) hD, fun g x ↦ pt_action g _ _ (hact g x)⟩

end IntegralPoints

open IntegralPoints

section LocalConstruction
open TensorProduct
variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => adicCompletion ℚ v
local notation "Oᵥ" => adicCompletionIntegers ℚ v
local notation "Lᵥ" => AlgebraicClosure Kᵥ

/-- Convert integral equations for the group of points to the precise
convolution representation required by flat prolongation. -/
lemma flat_of_coordinates [Finite V] (τ : GaloisRep Kᵥ (ZMod p) V)
    (h : IntegralCoordinates (L := Lᵥ) Oᵥ (fun g x ↦ τ g x)) :
    HasLocalFlatModel v τ := by
  have hs (g : Field.absoluteGaloisGroup Kᵥ) : Function.Surjective (τ g) := by
    intro x
    exact ⟨τ g⁻¹ x, by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl⟩
  obtain ⟨H, c, hopf, fl, fin, et, f, hf, ha, hg⟩ := IntegralPoints.realise
    (fun g x ↦ τ g x) (fun g ↦ map_zero (τ g)) hs h
  let e := Equiv.ofBijective f hf
  let F : Additive (Kᵥ ⊗[Oᵥ] H →ₐ[Kᵥ] Lᵥ) →+[Field.absoluteGaloisGroup Kᵥ] τ.Space :=
    { toFun := fun x ↦ e.symm x.toMul
      map_zero' := by
        have h1 : f 0 = 1 := by
          obtain ⟨x, hx⟩ := hf.2 1
          simpa [hx] using (ha 0 x).symm
        exact e.symm_apply_eq.mpr h1.symm
      map_add' := by
        intro a b
        apply e.symm_apply_eq.mpr
        change a.toMul * b.toMul = f (e.symm a.toMul + e.symm b.toMul)
        rw [ha, show f = e from rfl, e.apply_symm_apply, e.apply_symm_apply]
      map_smul' := by
        intro g x
        apply e.symm_apply_eq.mpr
        change g • x.toMul = f (τ g (e.symm x.toMul))
        rw [hg, show f = e from rfl, e.apply_symm_apply] }
  exact ⟨H, c, hopf, fl, fin, et, F, e.symm.bijective⟩

end LocalConstruction

namespace Reciprocal

open WeierstrassCurve

section Formula

variable {L : Type} [Field L] [CharZero L] {W : Affine L}

/-- The chart complementary to the rational point of order two (0,0).
The neutral element has coordinates (0,0) in this chart. -/
noncomputable def t : W.Point → L
  | .zero => 0
  | .some x _ _ => x⁻¹

noncomputable def r : W.Point → L
  | .zero => 0
  | .some x y _ => (y + x / 2) / x ^ 2

private def N (A B u v a b : L) : L :=
  (u + v) * (1 + B * u * v) + 2 * A * u * v + 2 * a * b

private def J (A B u v : L) : L :=
  1 + 2 * A * u + 3 * B * u ^ 2 + B * u * v * (3 + 2 * A * u + B * u ^ 2)

private def D (B u v : L) : L := 1 - B * u * v

set_option maxHeartbeats 1000000 in
omit [CharZero L] in
private lemma chord (a b c m n A B : L) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hA : A = m ^ 2 - a - b - c) (hB : B = a*b+c*(a+b)+2*m*n) (hn : n ^ 2 = a*b*c) :
    let u := a⁻¹
    let v := b⁻¹
    let y := (m*a+n) / a^2
    let z := (m*b+n) / b^2
    c⁻¹ * D B u v ^ 2 = N A B u v y z ∧
      ((-m*c-n) / c^2) * D B u v ^ 3 = y * J A B v u + z * J A B u v := by
  let C' (x y : L) := x*y^3+2*A*x*y^2+3*B*x*y+B*(3*y^2+2*A*y+B)
  have h₁ : (a*b-B)^2 = c*((a+b)*(a*b+B)+2*A*a*b+2*(m*a+n)*(m*b+n)) := by
    rw [hA,hB]
    linear_combination (4*m^2-2*c)*hn
  have h₂ : (-m*c-n)*(a*b-B)^3 = c^2*((m*a+n)*C' a b+(m*b+n)*C' b a) := by
    unfold C'
    rw [hA,hB]
    linear_combination
      (8*m^3*n^2 + 8*c*m^4*n + 12*a*c*m^2*n + 12*b*c*m^2*n - 8*c^2*m^2*n +
       8*a*b*c*m^3 + 4*a*c^2*m^3 + 4*b*c^2*m^3 + 4*a^2*c^2*m + 4*b^2*c^2*m -
       4*a*c^3*m - 4*b*c^3*m) * hn
  dsimp only [N,J,D]
  constructor
  · field_simp
    linear_combination h₁
  · field_simp
    unfold C' at h₂
    linear_combination h₂

variable (h₁ : W.a₁ = 1) (h₃ : W.a₃ = 0) (h₆ : W.a₆ = 0)

include h₁ h₃ h₆ in
private lemma curve (P : W.Point) (hx : P ≠ 0 → t P ≠ 0) :
    r P ^ 2 = t P + (W.a₂ + 1/4) * t P ^ 2 + W.a₄ * t P ^ 3 := by
  rcases P with _ | ⟨x,y,h⟩
  · simp [t,r]
  have h0 : x ≠ 0 := by simpa [t] using hx (Affine.Point.some_ne_zero h)
  have he := (Affine.equation_iff _ _).mp h.1
  rw [h₁,h₃,h₆] at he
  simp only [r,t]
  field_simp
  linear_combination 16 * he

include h₁ h₃ in
private lemma neg_r (P : W.Point) : r (-P) = -r P := by
  rcases P with _ | ⟨x,y,h⟩
  · change (0 : L) = -0; rw [neg_zero]
  rw [Affine.Point.neg_some]
  simp only [r, Affine.negY, h₁,h₃]
  ring

omit [CharZero L] in
private lemma neg_t (P : W.Point) : t (-P) = t P := by
  cases P <;> rfl

variable [DecidableEq L]

include h₁ h₃ h₆ in
private lemma chord_affine {x y u v : L} (h : W.Nonsingular x y) (k : W.Nonsingular u v)
    (hn : ¬ (x = u ∧ y = W.negY u v)) (hx : x ≠ 0) (hu : u ≠ 0)
    (hc : W.addX x u (W.slope x u y v) ≠ 0) :
    let P := Affine.Point.some x y h
    let Q := Affine.Point.some u v k
    let A := W.a₂ + 1/4
    let B := W.a₄
    t (P+Q) * D B (t P) (t Q) ^ 2 = N A B (t P) (t Q) (r P) (r Q) ∧
      r (P+Q) * D B (t P) (t Q) ^ 3 =
        r P * J A B (t Q) (t P) + r Q * J A B (t P) (t Q) := by
  let l := W.slope x u y v
  let c := W.addX x u l
  let m := l + 1/2
  let n := y - l*x
  have hv : v = l * (u - x) + y := by
    by_cases e : x = u
    · have hy := Affine.Y_eq_of_Y_ne h.1 k.1 e (fun he ↦ hn ⟨e,he⟩)
      rw [e,sub_self,mul_zero,zero_add,hy]
    · unfold l
      rw [Affine.slope_of_X_ne e]
      field_simp [sub_ne_zero.mpr e]
      ring
  have he := Affine.addPolynomial_slope h.1 k.1 hn
  rw [Affine.addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective,
    h₁,h₃,h₆] at he
  have eb := congrArg Cubic.b he
  have ec := congrArg Cubic.c he
  have ed := congrArg Cubic.d he
  dsimp only at eb ec ed
  have hA : W.a₂ + 1/4 = m^2-x-u-c := by
    dsimp only [m,c,l]; linear_combination eb
  have hB : W.a₄ = x*u+c*(x+u)+2*m*n := by
    dsimp only [m,n,c,l]; linear_combination ec
  have hN : n^2 = x*u*c := by
    dsimp only [n,c,l]; linear_combination -ed
  dsimp only
  rw [Affine.Point.add_some hn]
  simp only [t,r]
  have ey : y + x/2 = m*x+n := by dsimp only [m,n]; ring
  have ev : v + u/2 = m*u+n := by rw [hv]; dsimp only [m,n]; ring
  have ez : W.addY x u y l + c/2 = -m*c-n := by
    simp only [Affine.addY, Affine.negY, Affine.negAddY, h₁,h₃,c,m,n]
    ring
  rw [ey,ev,show W.addY x u y (W.slope x u y v) + W.addX x u (W.slope x u y v)/2 =
      -m*c-n from ez]
  exact chord x u c m n _ _ hx hu hc hA hB hN

include h₁ h₃ h₆ in
private lemma addition (P Q : W.Point) (hp : P ≠ 0 → t P ≠ 0)
    (hq : Q ≠ 0 → t Q ≠ 0) (hs : P + Q ≠ 0 → t (P+Q) ≠ 0) :
    let A := W.a₂ + 1/4
    let B := W.a₄
    t (P+Q) * D B (t P) (t Q) ^ 2 = N A B (t P) (t Q) (r P) (r Q) ∧
      r (P+Q) * D B (t P) (t Q) ^ 3 =
        r P * J A B (t Q) (t P) + r Q * J A B (t P) (t Q) := by
  rcases P with _ | ⟨x,y,h⟩
  · change t (0 + Q) * D _ 0 _ ^ 2 = N _ _ 0 _ 0 _ ∧
      r (0 + Q) * D _ 0 _ ^ 3 = 0 * J _ _ _ 0 + _ * J _ _ 0 _
    simp [D,N,J]
  rcases Q with _ | ⟨u,v,k⟩
  · change t (_ + (0 : W.Point)) * D _ _ 0 ^ 2 = N _ _ _ 0 _ 0 ∧
      r (_ + (0 : W.Point)) * D _ _ 0 ^ 3 = _ * J _ _ 0 _ + 0 * J _ _ _ 0
    simp [D,N,J]
  by_cases he : x = u ∧ y = W.negY u v
  · have e : Affine.Point.some u v k = -Affine.Point.some x y h := by
      exact eq_neg_of_add_eq_zero_right (Affine.Point.add_of_Y_eq he.1 he.2)
    have hc := curve h₁ h₃ h₆ _ hp
    dsimp only
    rw [e, add_neg_cancel, neg_r h₁ h₃, neg_t]
    simp only [N, t, r] at hc ⊢
    constructor
    · linear_combination 2 * hc
    · ring
  apply chord_affine h₁ h₃ h₆ h k he
  · simpa [t] using hp (Affine.Point.some_ne_zero h)
  · simpa [t] using hq (Affine.Point.some_ne_zero k)
  · rw [Affine.Point.add_some he] at hs
    simpa [t] using hs (Affine.Point.some_ne_zero _)

omit [CharZero L] in
private lemma odd_nonzero {n : ℕ} (ho : Odd n) {P : W.Point}
    (hne : P ≠ 0) (h : P + P = 0) : (n : ℤ) • P ≠ 0 := by
  obtain ⟨a, rfl⟩ := ho
  rw [natCast_zsmul, add_smul, one_smul, mul_comm, mul_smul, two_smul, h, smul_zero, zero_add]
  exact hne

include h₁ h₃ h₆ in
private lemma avoids_two {n : ℕ} (ho : Odd n) (P : W.Point) (hp : (n : ℤ) • P = 0)
    (hne : P ≠ 0) : t P ≠ 0 ∧ r P ≠ 0 := by
  rcases P with _ | ⟨x,y,h⟩
  · exact (hne rfl).elim
  have hy : y ≠ W.negY x y := fun e ↦
    odd_nonzero ho hne (Affine.Point.add_self_of_Y_eq e) hp
  rw [Affine.negY, h₁, h₃] at hy
  have hx : x ≠ 0 := by
    intro e
    have he := (Affine.equation_iff _ _).mp h.1
    simp [e,h₃,h₆] at he
    simp [e,he] at hy
  refine ⟨inv_ne_zero hx, div_ne_zero ?_ (pow_ne_zero _ hx)⟩
  intro e
  apply hy
  linear_combination 2 * e

end Formula

section Integrality

variable {R L : Type} [CommRing R] [Field L] [Algebra R L]

/-- The constant coefficient is a unit even when the leading coefficient
vanishes modulo the residue characteristic. -/
private lemma psi_constant [IsLocalRing R] (E : WeierstrassCurve R)
    (h₃ : E.a₃ = 0) (h₆ : E.a₆ = 0) (hd : IsUnit E.Δ) {n : ℕ} (ho : Odd n) :
    IsUnit ((E.ΨSq (n : ℤ)).coeff 0) := by
  classical
  let F := E.map (residue R)
  haveI : F.IsElliptic := ⟨by rw [show F = E.map (residue R) from rfl, map_Δ]; exact hd.map _⟩
  have h : F.toAffine.Nonsingular 0 0 := by
    rw [← Affine.equation_iff_nonsingular, Affine.equation_iff]
    simp [F, h₆]
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [coeff_zero_eq_eval_zero, ← eval_map_apply, ← WeierstrassCurve.map_ΨSq, map_zero]
  intro e
  have hy : (0 : ResidueField R) = F.toAffine.negY 0 0 := by simp [Affine.negY, F, h₃]
  exact odd_nonzero ho (Affine.Point.some_ne_zero h) (Affine.Point.add_self_of_Y_eq hy)
    ((psiSq_eval_eq_zero_iff_nsmul_eq_zero F h).mp e)

private lemma inv_integral [Nontrivial R] (f : R[X]) {x : L} (hx : x ≠ 0)
    (h : (f.map (algebraMap R L)).eval x = 0) (hu : IsUnit (f.coeff 0)) :
    _root_.IsIntegral R x⁻¹ := by
  letI := (isUnit_iff_ne_zero.mpr hx).invertible
  have he : aeval x⁻¹ f.reverse = 0 := by
    rw [aeval_def, ← invOf_eq_inv, eval₂_reverse_eq_zero_iff, eval₂_eq_eval_map, h]
  have hh := (isIntegral_leadingCoeff_smul _ _ he).smul (↑hu.unit⁻¹ : R)
  rwa [reverse_leadingCoeff, trailingCoeff_eq_coeff_zero hu.ne_zero, smul_smul,
    show (↑hu.unit⁻¹ : R) * f.coeff 0 = 1 from hu.unit.inv_mul, one_smul] at hh

/-- A denominator already in an algebra can be inverted in that algebra
if its inverse in the ambient ring is integral. -/
private lemma invert {S : Type} [CommRing S] [Algebra R S]
    {H : Subalgebra R S} {a b : S} (ha : a ∈ H) (hab : a*b = 1)
    (hb : _root_.IsIntegral R b) : b ∈ H := by
  let x : H := ⟨a, ha⟩
  letI : Invertible b := ⟨a, hab, (mul_comm _ _).trans hab⟩
  obtain ⟨p,hm,hp⟩ := hb.tower_top (A := H)
  have hx : IsUnit x := by
    refine .of_mul_eq_one (-p.reverse.divX.eval x) ?_
    nth_rewrite 1 [mul_neg, ← eval_X (x := x), ← eval_mul, ← hm, ← coeff_zero_reverse,
      ← add_eq_zero_iff_neg_eq, ← eval_C (a := p.reverse.coeff 0), ← eval_add, X_mul_divX_add,
      ← (injective_iff_map_eq_zero' (algebraMap H S)).mp Subtype.val_injective, ← eval₂_hom]
    exact (eval₂_reverse_eq_zero_iff (algebraMap H S) b p).mpr hp
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp hx
  have he : a * z.val = 1 := congrArg Subtype.val hz
  exact (show z.val = b from (IsUnit.of_mul_eq_one b hab).mul_right_inj.mp
    (he.trans hab.symm)) ▸ z.property

end Integrality

section Denominator

variable {L : Type} [Field L] [CharZero L]

/-- Combining the addition formulas for Q and -Q eliminates the ordinates. -/
private lemma symmetric (A B u v a b q s : L)
    (hu : u ≠ 0 → a ≠ 0) (hv : v ≠ 0 → b ≠ 0)
    (ha : a^2 = u + A*u^2 + B*u^3) (hb : b^2 = v + A*v^2 + B*v^3)
    (hq : q * D B u v ^ 2 = N A B u v a b)
    (hs : s * D B u v ^ 2 = N A B u v a (-b)) :
    (q + s) * D B u v ^ 2 = 2*((u+v)*(1+B*u*v)+2*A*u*v) ∧
    q * s * D B u v ^ 2 = (u-v)^2 := by
  unfold N at hq hs
  have hd : D B u v ≠ 0 := by
    intro e
    have hu' : u ≠ 0 := by intro h; simp [D,h] at e
    have hv' : v ≠ 0 := by intro h; simp [D,h] at e
    apply mul_ne_zero (hu hu') (hv hv')
    rw [e] at hq hs
    linear_combination (hs - hq) / 4
  constructor
  · linear_combination hq + hs
  · apply mul_right_cancel₀ (pow_ne_zero 2 hd)
    rw [show q*s*D B u v^2*D B u v^2 = (q*D B u v^2)*(s*D B u v^2) by ring, hq, hs]
    unfold D
    linear_combination -4*b^2 * ha - 4*(u + A*u^2 + B*u^3) * hb

attribute [local instance] Ideal.Quotient.field in
/-- If the denominator vanishes in a residue field then u=v, B*u²=1
and A*u=-2. This contradicts the unit discriminant condition. -/
private lemma unit_den {S : Type} [CommRing S] (A B u v q s : S)
    (h2 : IsUnit (2 : S)) (hd : IsUnit (A^2 - 4*B))
    (hs : (q+s)*(1-B*u*v)^2 = 2*((u+v)*(1+B*u*v)+2*A*u*v))
    (hp : q*s*(1-B*u*v)^2 = (u-v)^2) : IsUnit (1-B*u*v) := by
  by_contra hn
  obtain ⟨I,hI,hmem⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hn)
  let f := Ideal.Quotient.mk I
  have e : f (1-B*u*v) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hs' := congrArg f hs
  have hp' := congrArg f hp
  rw [map_mul, map_pow, e, zero_pow (by decide), mul_zero, map_pow, map_sub] at hp'
  have he : f u = f v := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hp'.symm)
  rw [map_mul, map_pow, e, zero_pow (by decide), mul_zero, map_mul] at hs'
  have hh := (mul_eq_zero.mp hs'.symm).resolve_left (h2.map f).ne_zero
  rw [map_sub, map_one, map_mul, map_mul, ← he] at e
  have eb := (sub_eq_zero.mp e).symm
  have hu : f u ≠ 0 := by intro h; simp [h] at eb
  simp only [map_add, map_mul, map_one, ← he, eb] at hh
  have ea : f A * f u = -2 := by
    apply mul_left_cancel₀ (mul_ne_zero (h2.map f).ne_zero hu)
    rw [map_ofNat] at hh ⊢
    linear_combination hh
  apply (hd.map f).ne_zero
  rw [map_sub, map_pow, map_mul, map_ofNat]
  apply mul_right_cancel₀ (pow_ne_zero 2 hu)
  linear_combination (f A * f u - 2) * ea - 4 * eb

end Denominator

section Charts

variable {R L X K : Type} [CommRing R] [Field L] [Algebra R L] [CharZero L]
    [AddCommGroup X] [Finite X] [Field K] [Algebra K L]

omit [CharZero L] in
private lemma denominator {A B : R} (h2 : IsUnit (2 : R)) (hd : IsUnit (A^2 - 4*B))
    {u v q s : L} (hu : _root_.IsIntegral R u) (hv : _root_.IsIntegral R v)
    (hq : _root_.IsIntegral R q) (hs : _root_.IsIntegral R s)
    (h : let a := algebraMap R L A
         let b := algebraMap R L B
         (q+s)*D b u v^2 = 2*((u+v)*(1+b*u*v)+2*a*u*v) ∧ q*s*D b u v^2 = (u-v)^2) :
    D (algebraMap R L B) u v ≠ 0 ∧ _root_.IsIntegral R (D (algebraMap R L B) u v)⁻¹ := by
  let S := integralClosure R L
  let f := algebraMap R S
  let a : S := ⟨u, hu⟩
  let b : S := ⟨v, hv⟩
  let c : S := ⟨q, hq⟩
  let d : S := ⟨s, hs⟩
  have hh := unit_den (f A) (f B) a b c d (by simpa only [map_ofNat] using h2.map f)
    (by simpa only [map_ofNat, map_sub, map_mul, map_pow] using hd.map f) (Subtype.ext h.1) (Subtype.ext h.2)
  let z := D (algebraMap R L B) u v
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hh
  have e : z * y.val = 1 := congrArg Subtype.val hy
  exact ⟨left_ne_zero_of_mul_eq_one e, (inv_eq_of_mul_eq_one_right e).symm ▸ y.property⟩

set_option maxHeartbeats 600000 in
private lemma chart (A B : R) (h2 : IsUnit (2 : R)) (hd : IsUnit (A^2 - 4*B))
    (τ : (L ≃ₐ[K] L) → X → X) (u a : X → L)
    (ht : ∀ x, _root_.IsIntegral R (u x))
    (hsep : ∀ x y, u x = u y → a x = a y → x = y)
    (he : ∀ g x, u (τ g x) = g (u x) ∧ a (τ g x) = g (a x))
    (hn : ∀ x, u (-x) = u x ∧ a (-x) = -a x)
    (hz : ∀ x, u x ≠ 0 → a x ≠ 0)
    (heq : ∀ x, a x ^ 2 = u x + algebraMap R L A * u x ^ 2 + algebraMap R L B * u x ^ 3)
    (hadd : ∀ x y, let f := algebraMap R L A
                   let b := algebraMap R L B
                   u (x+y) * D b (u x) (u y) ^ 2 = N f b (u x) (u y) (a x) (a y) ∧
                   a (x+y) * D b (u x) (u y) ^ 3 =
                     a x * J f b (u y) (u x) + a y * J f b (u x) (u y)) :
    IntegralPoints.IntegralCoordinates R τ := by
  let H := Algebra.adjoin R ({u,a} : Set (X → L))
  let M := IntegralPoints.products H
  have hu : u ∈ H := Algebra.subset_adjoin (Set.mem_insert _ _)
  have ha : a ∈ H := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let j := algebraMap R L
  let d (w : X × X) := D (j B) (u w.1) (u w.2)
  have hd' (w : X × X) : d w ≠ 0 ∧ _root_.IsIntegral R (d w)⁻¹ := by
    obtain ⟨x,y⟩ := w
    apply denominator h2 hd (ht x) (ht y) (ht (x+y)) (ht (x + -y))
    have hs := (hadd x (-y)).1
    rw [(hn y).1, (hn y).2] at hs
    exact symmetric _ _ _ _ _ _ _ _ (hz x) (hz y) (heq x) (heq y) (hadd x y).1 hs
  let l (f : X → L) (w : X × X) := f w.1
  let m (f : X → L) (w : X × X) := f w.2
  have hl (f : X → L) (hf : f ∈ H) : l f ∈ M := by
    simpa [l] using IntegralPoints.product_mem hf H.one_mem
  have hm (f : X → L) (hf : f ∈ H) : m f ∈ M := by
    simpa [m] using IntegralPoints.product_mem H.one_mem hf
  let F := algebraMap R (X × X → L)
  have hD : d ∈ M := M.sub_mem M.one_mem (M.mul_mem
    (M.mul_mem (M.algebraMap_mem B) (hl u hu)) (hm u hu))
  let e (w : X × X) := (d w)⁻¹
  have ei : e ∈ M := invert hD (show d * e = 1 from funext fun w ↦ mul_inv_cancel₀ (hd' w).1)
    (IntegralPoints.integral_fun fun w ↦ (hd' w).2)
  have two : (2 : X × X → L) ∈ M := by simp
  have three : (3 : X × X → L) ∈ M := by simp
  have hA : F A ∈ M := M.algebraMap_mem _
  have hB : F B ∈ M := M.algebraMap_mem _
  let C' (s t : X × X → L) := 1 + 2 * F A * s + 3 * F B * s ^ 2 +
    F B * s * t * (3 + 2 * F A * s + F B * s ^ 2)
  have hj (s t : X × X → L) (hs : s ∈ M) (ht : t ∈ M) : C' s t ∈ M :=
    M.add_mem (M.add_mem (M.add_mem M.one_mem (M.mul_mem (M.mul_mem two hA) hs))
      (M.mul_mem (M.mul_mem three hB) (M.pow_mem hs _)))
      (M.mul_mem (M.mul_mem (M.mul_mem hB hs) ht)
        (M.add_mem (M.add_mem three (M.mul_mem (M.mul_mem two hA) hs))
          (M.mul_mem hB (M.pow_mem hs _))))
  refine ⟨{u,a}, by simp, fun x y h ↦ hsep x y (h u (by simp)) (h a (by simp)), ?_⟩
  intro f hf
  rcases Set.mem_insert_iff.mp hf with rfl | h
  · refine ⟨ht, fun g x ↦ (he g x).1, ?_, ?_⟩
    · rw [show (fun x ↦ f (-x)) = f from funext fun x ↦ (hn x).1]; exact hu
    · let b := (l f + m f) * (1 + F B * l f * m f) +
        2 * F A * l f * m f + 2 * l a * m a
      have h' : b ∈ M :=
        M.add_mem (M.add_mem (M.mul_mem (M.add_mem (hl f hu) (hm f hu))
          (M.add_mem M.one_mem (M.mul_mem (M.mul_mem hB (hl f hu)) (hm f hu))))
          (M.mul_mem (M.mul_mem (M.mul_mem two hA) (hl f hu)) (hm f hu)))
          (M.mul_mem (M.mul_mem two (hl a ha)) (hm a ha))
      suffices (fun w : X × X ↦ f (w.1 + w.2)) = b * e ^ 2 from this.symm ▸ M.mul_mem h' (M.pow_mem ei _)
      funext w
      change f (w.1 + w.2) = N (j A) (j B) _ _ _ _ * (d w)⁻¹ ^ 2
      rw [← (hadd w.1 w.2).1, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ (hd' w).1)]
  · obtain rfl := Set.mem_singleton_iff.mp h
    refine ⟨?_, fun g x ↦ (he g x).2, ?_, ?_⟩
    · intro x
      apply _root_.IsIntegral.of_pow (n := 2) (by decide)
      rw [heq]
      exact ((ht x).add (isIntegral_algebraMap.mul ((ht x).pow _))).add
        (isIntegral_algebraMap.mul ((ht x).pow _))
    · rw [show (fun x ↦ f (-x)) = -f from funext fun x ↦ (hn x).2]; exact H.neg_mem ha
    · let b := l f * C' (m u) (l u) + m f * C' (l u) (m u)
      have h' : b ∈ M := M.add_mem (M.mul_mem (hl f ha) (hj _ _ (hm _ hu) (hl _ hu)))
        (M.mul_mem (hm f ha) (hj _ _ (hl _ hu) (hm _ hu)))
      suffices (fun w : X × X ↦ f (w.1 + w.2)) = b * e ^ 3 from this.symm ▸ M.mul_mem h' (M.pow_mem ei _)
      funext w
      change f (w.1 + w.2) = (f w.1 * J (j A) (j B) (u w.2) (u w.1) +
        f w.2 * J (j A) (j B) (u w.1) (u w.2)) * (d w)⁻¹ ^ 3
      rw [← (hadd w.1 w.2).2, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ (hd' w).1)]

end Charts

section Good

variable {L : Type} [Field L]

private lemma separate {W : Affine L} (P Q : W.Point)
    (hp : P ≠ 0 → t P ≠ 0) (hq : Q ≠ 0 → t Q ≠ 0)
    (h : t P = t Q) (e : r P = r Q) : P = Q := by
  rcases P with _ | ⟨x,y,m⟩
  · by_contra hn
    exact hq (Ne.symm hn) h.symm
  rcases Q with _ | ⟨u,v,n⟩
  · exact (hp (Affine.Point.some_ne_zero m) h).elim
  have hx : x ≠ 0 := by simpa [t] using hp (Affine.Point.some_ne_zero m)
  have : x = u := inv_injective h
  subst u
  rw [Affine.Point.some.injEq]
  exact ⟨rfl, add_right_cancel ((div_left_inj' (pow_ne_zero 2 hx)).mp e)⟩

variable {R K : Type} [CommRing R] [IsLocalRing R] [Field K] [CharZero K]
    [Algebra R (AlgebraicClosure K)] [DecidableEq K] [DecidableEq (AlgebraicClosure K)]
    {p : ℕ}

local notation "Ω" => AlgebraicClosure K

set_option maxHeartbeats 600000 in
/-- Odd torsion for an integral model with unit discriminant and a rational
section (0,0) of order two. The residue characteristic may divide p. -/
lemma good_coordinates (E : WeierstrassCurve K) [E.IsElliptic]
    (W : WeierstrassCurve R)
    (hW : E.map (algebraMap K Ω) = W.map (algebraMap R Ω))
    (h₁ : W.a₁ = 1) (h₃ : W.a₃ = 0) (h₆ : W.a₆ = 0)
    (h2 : IsUnit (2 : R)) (hd : IsUnit W.Δ) (ho : Odd p) (hpos : 0 < p) :
    IntegralPoints.IntegralCoordinates (L := Ω) R (fun g x ↦ E.galoisRep p hpos g x) := by
  let F := E.map (algebraMap K Ω)
  let V := E.AbsoluteTorsion p
  haveI : Finite V := F.n_torsion_finite hpos
  have f1 : F.a₁ = 1 := by simp [F,hW,h₁]
  have f3 : F.a₃ = 0 := by simp [F,hW,h₃]
  have f6 : F.a₆ = 0 := by simp [F,hW,h₆]
  have h4 : IsUnit (4 : R) := by convert h2.pow 2 using 1; ring
  let A := W.a₂ + (↑h4.unit⁻¹ : R)
  have e4 : 4 * A = 4 * W.a₂ + 1 := by
    unfold A
    rw [mul_add, show (4 : R) * (↑h4.unit⁻¹ : R) = 1 from h4.unit.mul_inv]
  have hd' : IsUnit (A^2 - 4 * W.a₄) := by
    have he : W.Δ = 16 * W.a₄^2 * (A^2 - 4*W.a₄) := by
      simp only [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈,h₁,h₃,h₆]
      linear_combination -W.a₄^2 * (4*A+4*W.a₂+1) * e4
    rw [he] at hd
    exact isUnit_of_mul_isUnit_right hd
  have eA : algebraMap R Ω A = F.a₂ + 1/4 := by
    apply mul_left_cancel₀ (by norm_num : (4 : Ω) ≠ 0)
    have e := congrArg (algebraMap R Ω) e4
    simp only [map_mul,map_ofNat,map_add,map_one] at e
    rw [e, show F = W.map (algebraMap R Ω) from hW, map_a₂]
    ring
  have eB : algebraMap R Ω W.a₄ = F.a₄ := by rw [show F = W.map (algebraMap R Ω) from hW, map_a₄]
  have hz (x : V) : x.val ≠ 0 → t x.val ≠ 0 ∧ r x.val ≠ 0 :=
    avoids_two f1 f3 f6 ho _ ((Submodule.mem_torsionBy_iff _ _).mp x.property)
  have ht (x : V) : x.val ≠ 0 → t x.val ≠ 0 := fun h ↦ (hz x h).1
  refine chart A W.a₄ h2 hd' (fun g x ↦ E.galoisRep p hpos g x)
    (fun x ↦ t x.val) (fun x ↦ r x.val) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨_ | ⟨x,y,h⟩, hx⟩
    · exact isIntegral_zero
    · have nx := (ht ⟨.some x y h,hx⟩) (Affine.Point.some_ne_zero h)
      have e : (F.ΨSq (p : ℤ)).eval x = 0 :=
        (psiSq_eval_eq_zero_iff_nsmul_eq_zero F h).mpr ((Submodule.mem_torsionBy_iff _ _).mp hx)
      rw [show F = W.map (algebraMap R Ω) from hW, map_ΨSq] at e
      exact inv_integral _ (by simpa [t] using nx : x ≠ 0) e (psi_constant W h₃ h₆ hd ho)
  · exact fun x y h e ↦ Subtype.ext (separate _ _ (ht x) (ht y) h e)
  · rintro g ⟨_ | ⟨x,y,h⟩, _⟩
    · exact ⟨(map_zero g).symm,(map_zero g).symm⟩
    · change (g x)⁻¹ = g x⁻¹ ∧ (g y + g x/2)/(g x)^2 = g ((y + x/2)/x^2)
      simp [map_ofNat]
  · exact fun x ↦ ⟨neg_t x.val,neg_r f1 f3 x.val⟩
  · intro x hh
    exact (hz x (fun e ↦ hh (by rw [e]; rfl))).2
  · intro x
    rw [eA,eB]
    exact curve f1 f3 f6 _ (ht x)
  · intro x y
    dsimp only
    rw [eA,eB]
    exact addition f1 f3 f6 _ _ (ht x) (ht y) (ht (x+y))

end Good
end Reciprocal

/-!
## Odd places where two roots collide

Write u = 1/(x-d), r = (y+x/2)/(x-d)^2. With d chosen at one of
the colliding roots, r² = u + A u² + B u³ where A is a unit and
0 < ‖B‖ < 1. The next lemmas track the loss of integrality of u by
the depth log(max 1 ‖u‖). The unordered depths of P+Q and P-Q are
obtained by folding the sum and difference into [0,-log ‖B‖].

We use these formulas twice. First they put every depth on the grid
of base-field scales. Then, after scaling, they show that the integral
algebra of functions on torsion is stable under the group operations.
-/

namespace Components
open IsUltrametricDist Real
noncomputable section
variable {L G : Type} [NormedField L] [IsUltrametricDist L] [AddCommGroup G]

lemma dom {x y : L} (h : ‖y‖ < ‖x‖) : ‖x+y‖ = ‖x‖ := by
  refine le_antisymm ((norm_add_le_max _ _).trans (max_le le_rfl h.le)) ?_
  have he := norm_add_le_max (x+y) (-y)
  rw [add_neg_cancel_right, norm_neg] at he
  exact (le_max_iff.mp he).resolve_right (not_le.mpr h)

lemma sub_dom {x y : L} (h : ‖y‖ < ‖x‖) : ‖x-y‖ = ‖x‖ := by
  rw [sub_eq_add_neg]
  exact dom (by rwa [norm_neg])

lemma sub_max (x y : L) : ‖x-y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using norm_add_le_max x (-y)

def depth (x : L) : ℝ := log (max 1 ‖x‖)

omit [IsUltrametricDist L] in
lemma depth_exp (x : L) : exp (depth x) = max 1 ‖x‖ :=
  exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

omit [IsUltrametricDist L] in
lemma depth_nn (x : L) : 0 ≤ depth x := log_nonneg (le_max_left _ _)

omit [IsUltrametricDist L] in
lemma depth_le (x : L) : ‖x‖ ≤ exp (depth x) := by rw [depth_exp]; exact le_max_right ..

omit [IsUltrametricDist L] in
lemma depth_eq {x : L} (h : 0 < depth x) : ‖x‖ = exp (depth x) := by
  have e := exp_lt_exp.mpr h
  rw [exp_zero,depth_exp] at e
  rw [depth_exp,max_eq_right ((lt_max_iff.mp e).resolve_left (lt_irrefl _)).le]

omit [IsUltrametricDist L] in
lemma depth_zero {x : L} : depth x = 0 ↔ ‖x‖ ≤ 1 := by
  rw [← exp_injective.eq_iff,depth_exp,exp_zero,max_eq_left_iff]

omit [IsUltrametricDist L] in
lemma depth_of {x : L} {i : ℝ} (h : ‖x‖ = exp i) (hi : 0 ≤ i) : depth x = i := by
  rw [← exp_injective.eq_iff,depth_exp,h,max_eq_right (one_le_exp_iff.mpr hi)]

omit [IsUltrametricDist L] in
lemma epmul {x y : L} {i j : ℝ} (hx : ‖x‖ ≤ exp i) (hy : ‖y‖ ≤ exp j) :
    ‖x*y‖ ≤ exp (i+j) := by
  rw [norm_mul,exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (exp_pos _).le

lemma epadd {x y : L} {i j k : ℝ} (hx : ‖x‖ ≤ exp i) (hy : ‖y‖ ≤ exp j)
    (hi : i ≤ k) (hj : j ≤ k) : ‖x+y‖ ≤ exp k :=
  (norm_add_le_max x y).trans (max_le (hx.trans (exp_le_exp.mpr hi)) (hy.trans (exp_le_exp.mpr hj)))

omit [IsUltrametricDist L] in
lemma epdiv {x y : L} {i j k : ℝ} (h : ‖x*y^2‖ ≤ exp i) (hy : ‖y‖ = exp j)
    (hk : i-2*j ≤ k) : ‖x‖ ≤ exp k := by
  rw [norm_mul,norm_pow,hy,← Real.exp_nat_mul] at h
  refine le_trans ?_ (exp_le_exp.mpr hk)
  rw [exp_sub, le_div_iff₀ (exp_pos _)]
  simpa using h
def N (A B u v a b : L) : L :=
  (u + v) * (1 + B * u * v) + 2 * A * u * v + 2 * a * b

def J (A B u v : L) : L :=
  1 + 2 * A * u + 3 * B * u ^ 2 + B * u * v * (3 + 2 * A * u + B * u ^ 2)

def D (B u v : L) : L := 1 - B * u * v

/-- Reciprocal coordinates for a finite group of odd exponent on a nodal model.
The second nonconstant coefficient B has norm exp(-b). -/
structure Law (G L : Type) [AddCommGroup G] [NormedField L] where
  A : L
  B : L
  b : ℝ
  u : G → L
  r : G → L
  bp : 0 < b
  hB : ‖B‖ = exp (-b)
  hA : ‖A‖ = 1
  two : ‖(2 : L)‖ = 1
  zero : u 0 = 0
  zero' : r 0 = 0
  neg : ∀ x, u (-x) = u x
  neg' : ∀ x, r (-x) = -r x
  sep : ∀ x y, u x = u y → r x = r y → x = y
  nz : ∀ x, u x ≠ 0 → r x ≠ 0
  eqn : ∀ x, r x ^ 2 = u x + A * u x ^ 2 + B * u x ^ 3
  add : ∀ x y, u (x+y) * D B (u x) (u y) ^ 2 = N A B (u x) (u y) (r x) (r y)
  add' : ∀ x y, r (x+y) * D B (u x) (u y) ^ 3 =
    r x * J A B (u y) (u x) + r y * J A B (u x) (u y)

namespace Law

variable (C : Law G L)

def h (x : G) := depth (C.u x)
def k (x y : G) := max 0 (C.h x + C.h y - C.b)
def high (x y : G) := C.h x + C.h y - 2*C.k x y

omit [IsUltrametricDist L] in
lemma hn (x : G) : 0 ≤ C.h x := depth_nn _

omit [IsUltrametricDist L] in
lemma h0 : C.h 0 = 0 := by simp [h, C.zero, depth_zero]

omit [IsUltrametricDist L] in
lemma hneg (x : G) : C.h (-x) = C.h x := by rw [h, C.neg, h]

omit [IsUltrametricDist L] in
lemma ub (x : G) : ‖C.u x‖ ≤ exp (C.h x) := depth_le _

omit [IsUltrametricDist L] in
lemma ue {x : G} (hx : 0 < C.h x) : ‖C.u x‖ = exp (C.h x) := depth_eq hx

lemma rb (x : G) (hx : C.h x ≤ C.b) : ‖C.r x‖ ≤ exp (C.h x) := by
  have hu := C.ub x
  have ha : ‖C.A‖ ≤ exp 0 := by rw [C.hA,exp_zero]
  have hb := C.hB.le
  suffices ‖C.r x ^ 2‖ ≤ exp (C.h x + C.h x) by
    rw [norm_pow,exp_add,← sq] at this
    exact le_of_sq_le_sq this (exp_pos _).le
  rw [C.eqn,show C.u x ^ 3 = C.u x ^ 2 * C.u x from pow_succ .., sq]
  exact epadd (epadd (k := C.h x + C.h x) hu (epmul ha (epmul hu hu)) (by linarith [C.hn x])
    (by linarith)) (epmul hb (epmul (epmul hu hu) hu)) le_rfl (by linarith)

lemma den_small {x y : G} (hxy : C.h x + C.h y < C.b) :
    ‖D C.B (C.u x) (C.u y)‖ = 1 := by
  have e := epmul (epmul C.hB.le (C.ub x)) (C.ub y)
  unfold D
  rw [sub_dom (e.trans_lt (by rw [norm_one,exp_lt_one_iff]; linarith)),norm_one]

lemma add_bound {x y : G} (hx : C.h x ≤ C.b) (hy : C.h y ≤ C.b) :
    ‖C.u (x+y) * D C.B (C.u x) (C.u y) ^ 2‖ ≤ exp (C.h x + C.h y) := by
  rw [C.add]
  have ho : ‖(1 : L)‖ ≤ exp 0 := by rw [norm_one,exp_zero]
  have ht : ‖(2 : L)‖ ≤ exp 0 := by rw [C.two,exp_zero]
  have ha : ‖C.A‖ ≤ exp 0 := by rw [C.hA,exp_zero]
  have hu := C.ub x
  have hv := C.ub y
  have hu' := C.hn x
  have hv' := C.hn y
  have hb := epmul (epmul C.hB.le hu) hv
  have hd := epadd (k := max 0 (-C.b+C.h x+C.h y)) ho hb (le_max_left ..) (le_max_right ..)
  have he := epadd (k := max (C.h x) (C.h y)) hu hv (le_max_left ..) (le_max_right ..)
  unfold N
  refine epadd (epadd (k := C.h x + C.h y) (epmul he hd) (epmul (epmul (epmul ht ha) hu) hv)
    ?_ (by linarith)) (epmul (epmul ht (C.rb x hx)) (C.rb y hy)) le_rfl (by linarith)
  rcases le_total (C.h x) (C.h y) with h|h
  · rw [max_eq_right h,add_comm (C.h y),add_le_add_iff_right]
    exact max_le hu' (by linarith)
  · rw [max_eq_left h,add_le_add_iff_left]
    exact max_le hv' (by linarith)

lemma smooth {x y : G} (hx : C.h x = 0) (hy : C.h y = 0) : C.h (x+y) = 0 := by
  have h := C.add_bound (hx.le.trans C.bp.le) (hy.le.trans C.bp.le)
  rw [norm_mul,norm_pow,C.den_small (by linarith [C.bp]),hx,hy,zero_add,exp_zero,one_pow,mul_one] at h
  exact depth_zero.mpr h

lemma strict (x : G) {p : ℕ} (hp : Odd p) (ht : p • x = 0) : C.h x < C.b := by
  by_contra! hx
  have hu := C.ue (C.bp.trans_le hx)
  have e : ‖C.B * C.u x * C.u x‖ = exp (-C.b+C.h x+C.h x) := by
    rw [norm_mul,norm_mul,C.hB,hu,exp_add,exp_add]
  have hd : ‖D C.B (C.u x) (C.u x)‖ = exp (-C.b+C.h x+C.h x) := by
    unfold D
    rw [norm_sub_rev,sub_dom (by rw [norm_one,e,one_lt_exp_iff];linarith [C.bp]),e]
  have hr : ‖C.r x ^ 2‖ ≤ exp (-C.b+C.h x+C.h x+C.h x) := by
    have ha : ‖C.A‖ ≤ exp 0 := by rw [C.hA,exp_zero]
    rw [C.eqn,show C.u x ^ 3 = C.u x ^ 2 * C.u x from pow_succ ..,sq]
    exact epadd (epadd (k := 2*C.h x) hu.le (epmul ha (epmul hu.le hu.le)) (by linarith [C.bp])
      (by linarith)) (epmul C.hB.le (epmul (epmul hu.le hu.le) hu.le)) (by linarith) (by linarith)
  have h2 : C.h (x+x) = 0 := by
    apply depth_zero.mpr
    have h := C.add x x
    unfold N at h
    have hh : C.u (x+x) * D C.B (C.u x) (C.u x)^2 = 2*2*C.r x ^ 2 := by
      linear_combination h - 2 * C.eqn x
    rw [← exp_zero]
    refine epdiv (i := -C.b+C.h x+C.h x+C.h x) ?_ hd (by linarith)
    rwa [hh,norm_mul,norm_mul,C.two,one_mul,one_mul]
  have hh (m : ℕ) : C.h (m • (x+x)) = 0 := by
    induction m with
    | zero => rw [zero_smul,C.h0]
    | succ m ih => rw [succ_nsmul]; exact C.smooth ih h2
  obtain ⟨m,rfl⟩ := hp
  rw [add_smul,mul_comm,mul_smul,two_smul,one_smul] at ht
  have h := hh m
  rw [eq_neg_of_add_eq_zero_left ht,C.hneg] at h
  linarith [C.bp]
variable [CharZero L]
omit [IsUltrametricDist L] in
lemma symm (x y : G) :
    (C.u (x+y) + C.u (x+ -y)) * D C.B (C.u x) (C.u y) ^ 2 =
      2*((C.u x+C.u y)*(1+C.B*C.u x*C.u y)+2*C.A*C.u x*C.u y) ∧
    C.u (x+y) * C.u (x+ -y) * D C.B (C.u x) (C.u y) ^ 2 = (C.u x-C.u y)^2 := by
  have h := C.add x y
  have g := C.add x (-y)
  rw [C.neg,C.neg'] at g
  exact Reciprocal.symmetric _ _ _ _ _ _ _ _ (C.nz x) (C.nz y) (C.eqn x) (C.eqn y) h g

variable (lt : ∀ x, C.h x < C.b)

include lt in
lemma sum_norm {x y : G} (h : C.h y ≤ C.h x) (hy : 0 < C.h y) :
    ‖(C.u (x+y) + C.u (x+ -y)) * D C.B (C.u x) (C.u y) ^ 2‖ = exp (C.h x+C.h y) := by
  have hx := hy.trans_le h
  have he : ‖2*C.A*C.u x*C.u y‖ = exp (C.h x+C.h y) := by
    rw [norm_mul,norm_mul,norm_mul,C.two,C.hA,C.ue hx,C.ue hy,one_mul,one_mul,exp_add]
  rw [(C.symm x y).1,norm_mul,C.two,one_mul,add_comm,dom,he]
  have h1 : ‖(1 : L)‖ ≤ exp 0 := by rw [norm_one,exp_zero]
  have hu := epadd (C.ub x) (C.ub y) le_rfl h
  have hv := epadd h1 (epmul (epmul C.hB.le (C.ub x)) (C.ub y))
    (le_max_left ..) (le_max_right ..)
  rw [he]
  refine (epmul hu hv).trans_lt (exp_lt_exp.mpr (add_lt_add_right (max_lt hy ?_) _))
  linarith [lt x]

include lt in
lemma unequal (x y : G) : C.h x + C.h y ≠ C.b := by
  wlog h : C.h y ≤ C.h x generalizing x y
  · rw [add_comm]; exact this y x (le_of_not_ge h)
  intro hxy
  have hy : 0 < C.h y := by linarith [lt x]
  have e := C.sum_norm lt h hy
  have h1 : ‖(1 : L)‖ ≤ exp 0 := by rw [norm_one,exp_zero]
  have hd : ‖D C.B (C.u x) (C.u y)‖ ≤ exp 0 := by
    unfold D
    rw [sub_eq_add_neg]
    apply epadd h1 _ le_rfl (le_refl 0)
    rw [norm_neg]
    exact (epmul (epmul C.hB.le (C.ub x)) (C.ub y)).trans (exp_le_exp.mpr (by linarith))
  have hu := epadd (C.ub (x+y)) (C.ub (x+ -y)) (le_max_left ..) (le_max_right ..)
  have ee := epmul hu (epmul hd hd)
  rw [← sq,e,exp_le_exp,hxy,add_zero,add_zero] at ee
  exact (max_lt (lt (x+y)) (lt (x+ -y))).not_ge ee

include lt in
lemma den (x y : G) : ‖D C.B (C.u x) (C.u y)‖ = exp (C.k x y) := by
  rcases (C.unequal lt x y).lt_or_gt with h|h
  · rw [C.den_small h,k,max_eq_left (by linarith),exp_zero]
  have e : ‖C.B * C.u x * C.u y‖ = exp (C.h x+C.h y-C.b) := by
    rw [norm_mul,norm_mul,C.hB,C.ue (by linarith [lt y]),C.ue (by linarith [lt x]),
      ← exp_add,← exp_add]
    congr 1; ring
  rw [D,norm_sub_rev,sub_dom (by rw [norm_one,e,one_lt_exp_iff];linarith),e,k,max_eq_right (by linarith)]

omit [CharZero L] [IsUltrametricDist L] in
lemma prod_low {z w d a : L} {i j l : ℝ}
    (hp : z*w*d^2 = a^2) (hw : ‖w‖ = exp (i+j-2*l)) (hd : ‖d‖ = exp l)
    (hij : j ≤ i) (ha : ‖a‖ ≤ exp i) (ha' : j < i → ‖a‖ = exp i) :
    depth z = i-j := by
  have e := congrArg norm hp
  rw [norm_mul,norm_mul,norm_pow,norm_pow,hw,hd,mul_assoc,← Real.exp_nat_mul,
    ← exp_add,Nat.cast_ofNat,sub_add_cancel] at e
  have e' : exp (i-j)*exp (i+j) = exp i ^ 2 := by rw [sq,← exp_add,← exp_add];congr 1;ring
  rcases hij.eq_or_lt with h|h
  · rw [← h,sub_self,depth_zero]
    apply le_of_mul_le_mul_right _ (exp_pos (i+j))
    rw [e,one_mul]
    rw [h,sub_self,exp_zero,one_mul] at e'
    rw [h,e']
    exact pow_le_pow_left₀ (norm_nonneg _) ha 2
  · apply depth_of _ (by linarith)
    apply mul_right_cancel₀ (exp_pos (i+j)).ne'
    rw [e,e',ha' h]

include lt in
lemma branches {x y : G} (h : C.h y ≤ C.h x) :
    (C.h (x+y) = C.high x y ∧ C.h (x+ -y) = C.h x - C.h y) ∨
    (C.h (x+ -y) = C.high x y ∧ C.h (x+y) = C.h x - C.h y) := by
  have hd := C.den lt x y
  have hp := (C.symm x y).2
  have ha : ‖C.u x-C.u y‖ ≤ exp (C.h x) :=
    (sub_max _ _).trans (max_le (C.ub _) ((C.ub _).trans (exp_le_exp.mpr h)))
  have ha' (he : C.h y < C.h x) : ‖C.u x-C.u y‖ = exp (C.h x) := by
    have hu := C.ue ((C.hn y).trans_lt he)
    rw [sub_dom ((C.ub y).trans_lt ((exp_lt_exp.mpr he).trans_eq hu.symm)),hu]
  have hu := epdiv (C.add_bound (lt x).le (lt y).le) hd (le_refl _)
  have hv := C.add_bound (lt x).le (lt (-y)).le
  rw [C.neg,C.hneg] at hv
  have hv' := epdiv hv hd (le_refl _)
  rcases (C.hn y).eq_or_lt with h0|hy
  · have hk : C.k x y = 0 := max_eq_left (by linarith [lt x])
    rw [high,hk,← h0,add_zero,mul_zero,sub_zero]
    by_cases hz : C.h x = 0
    · exact Or.inl ⟨(C.smooth hz h0.symm).trans hz.symm,
        (C.smooth hz ((C.hneg y).trans h0.symm)).trans hz.symm⟩
    have he := congrArg norm hp
    rw [norm_mul,norm_mul,norm_pow,hd,hk,exp_zero,one_pow,mul_one,norm_pow,
      ha' (h.lt_of_ne (by intro e; exact hz (e.symm.trans h0.symm))),sq] at he
    rw [hk,← h0,add_zero,mul_zero,sub_zero] at hu hv'
    have hh : ‖C.u (x+y)‖ = exp (C.h x) := by
      refine hu.antisymm (le_of_not_gt fun hl ↦ ?_)
      exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hl hv' (norm_nonneg _) (exp_pos _)).ne he
    rw [hh] at he
    exact Or.inl ⟨depth_of hh (C.hn x),depth_of (mul_left_cancel₀ (exp_pos _).ne' he) (C.hn x)⟩
  have hs := C.sum_norm lt h hy
  rw [norm_mul,norm_pow,hd,← Real.exp_nat_mul,Nat.cast_ofNat] at hs
  have hs' : ‖C.u (x+y) + C.u (x+ -y)‖ = exp (C.h x+C.h y-2*C.k x y) := by
    rw [exp_sub,eq_div_iff (exp_pos _).ne',hs]
  have hk : C.k x y < C.h y := max_lt hy (by linarith [lt x])
  have hn : 0 ≤ C.h x+C.h y-2*C.k x y := by linarith
  rcases le_max_iff.mp (hs'.symm.le.trans (norm_add_le_max _ _)) with g|g
  · have hm := hu.antisymm g
    rw [mul_comm (C.u (x+y))] at hp
    exact Or.inl ⟨depth_of hm hn,prod_low hp hm hd h ha ha'⟩
  · have hm := hv'.antisymm g
    exact Or.inr ⟨depth_of hm hn,prod_low hp hm hd h ha ha'⟩

def fold (b a : ℝ) := a - 2 * max 0 (a-b)

omit [IsUltrametricDist L] [CharZero L] in
lemma fold_lo {a b : ℝ} (h : a ≤ b) : fold b a = a := by
  rw [fold,max_eq_left (by linarith)];ring

lemma fold_hi {a b : ℝ} (h : b ≤ a) : fold b a = 2*b-a := by
  rw [fold,max_eq_right (by linarith)];ring

include lt in
lemma unordered (x y : G) :
    (C.h (x+y) = fold C.b (C.h x+C.h y) ∧ C.h (x+ -y) = |C.h x - C.h y|) ∨
    (C.h (x+ -y) = fold C.b (C.h x+C.h y) ∧ C.h (x+y) = |C.h x - C.h y|) := by
  rcases le_total (C.h y) (C.h x) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact C.branches lt h
  rw [add_comm x,show x + -y = -(y + -x) by abel,C.hneg,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr h),add_comm (C.h x)]
  exact C.branches lt h

def Walk (b a t i j : ℝ) :=
  ∃ m : ℤ, (t = i + m * (2*b) ∧ j = |i-a|) ∨
    (t = -i + m * (2*b) ∧ j = fold b (i+a))

lemma step {b a t i j l : ℝ} (_ha : 0 ≤ a) (_ha' : a < b) (hi : 0 ≤ i) (hi' : i < b)
    (w : Walk b a t i j)
    (e : (l = fold b (i+a) ∧ j = |i-a|) ∨ (j = fold b (i+a) ∧ l = |i-a|)) :
    Walk b a (t+a) l i := by
  have es : l+j = fold b (i+a) + |i-a| := by rcases e with h|h <;> linarith
  obtain ⟨m,⟨h,hj⟩|⟨h,hj⟩⟩ := w
  · have hl : l = fold b (i+a) := by linarith
    rcases le_total (i+a) b with r|r
    · rw [fold_lo r] at hl
      exact ⟨m,.inl ⟨by linarith,by rw [hl,add_sub_cancel_right,abs_of_nonneg hi]⟩⟩
    · rw [fold_hi r] at hl
      refine ⟨m+1,.inr ⟨by push_cast;linarith,?_⟩⟩
      rw [fold_hi (by linarith)]; linarith
  · have hl : l = |i-a| := by linarith
    rcases le_total a i with r|r
    · rw [abs_of_nonneg (by linarith)] at hl
      refine ⟨m,.inr ⟨by linarith,?_⟩⟩
      rw [fold_lo (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)] at hl
      exact ⟨m,.inl ⟨by linarith, by rw [show l-a = -i by linarith, abs_neg,abs_of_nonneg hi]⟩⟩

include lt in
/-- Consecutive multiples move by a constant increment on a circle of length
2b, with reflection at the two endpoints of the interval of depths. -/
lemma cycle (x : G) (n : ℕ) : Walk C.b (C.h x) (n*C.h x) (C.h (n • x)) (C.h (n • x + -x)) := by
  induction n with
  | zero =>
    rw [zero_smul,zero_add,C.hneg,C.h0]
    exact ⟨0,.inl ⟨by simp,by rw [zero_sub,abs_neg,abs_of_nonneg (C.hn _)]⟩⟩
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,succ_nsmul,add_neg_cancel_right]
    exact step (C.hn x) (lt x) (C.hn _) (lt _) ih (C.unordered lt _ _)

lemma lattice (x : G) {p : ℕ} (hp : Odd p) (ht : ∀ x : G, p • x = 0) :
    ∃ m : ℤ, (p : ℝ)*C.h x = m*(2*C.b) := by
  obtain ⟨m,e⟩ := C.cycle (fun y ↦ C.strict y hp (ht y)) x p
  rw [ht,C.h0] at e
  exact ⟨m,by rcases e with h|h <;> linarith⟩

set_option maxHeartbeats 800000 in
include lt in
lemma cross (x y : G) :
    (C.r (x+y)*C.u (x+ -y)+C.u (x+y)*C.r (x+ -y))*D C.B (C.u x) (C.u y)^3 =
      2*C.r x*(C.u x-C.u y)*(1-C.B*C.u y^2) := by
  have hd : D C.B (C.u x) (C.u y) ≠ 0 := norm_ne_zero_iff.mp
    ((C.den lt x y).trans_ne (exp_pos _).ne')
  have h := C.add x (-y)
  have h' := C.add' x (-y)
  rw [C.neg,C.neg'] at h h'
  apply mul_right_cancel₀ (pow_ne_zero 2 hd)
  trans (C.r (x+y)*D C.B (C.u x) (C.u y)^3) * (C.u (x+ -y)*D C.B (C.u x) (C.u y)^2) +
      (C.u (x+y)*D C.B (C.u x) (C.u y)^2) * (C.r (x+ -y)*D C.B (C.u x) (C.u y)^3)
  · ring
  rw [C.add',C.add,h,h']
  unfold J D N
  linear_combination -4 * C.r x * (1 + 2*C.A*C.u x + 3*C.B*C.u x^2 +
    C.B*C.u x*C.u y*(3+2*C.A*C.u x+C.B*C.u x^2)) * C.eqn y
end Law

end
end Components

namespace Components
open IsUltrametricDist Real
noncomputable section
variable {L G : Type} [NormedField L] [IsUltrametricDist L] [AddCommGroup G]

open scoped Classical
open IntegralPoints
variable {R K X : Type} [CommRing R] [Field K] [Algebra R L] [Algebra K L]

/-- Norm and integrality properties of the base valuation ring and its
algebraic closure used in constructing a model. -/
structure Base (R K L : Type) [CommRing R] [Field K] [NormedField L]
    [Algebra R L] [Algebra K L] : Prop where
  small : ∀ x : L, ‖x‖ ≤ 1 → IsIntegral R x
  base : ∀ x : R, ‖algebraMap R L x‖ ≤ 1
  lift : ∀ x : K, ‖algebraMap K L x‖ ≤ 1 → ∃ y : R, algebraMap R L y = algebraMap K L x

variable (B : Base R K L) {H : Subalgebra R (X → L)} [Finite X]

include B in
lemma cut {f : X → L} (hf : f ∈ H) :
    ∃ g ∈ H, ∀ x, (‖f x‖ = 1 → g x = 0) ∧ (‖f x‖ < 1 → ‖g x‖ = 1) ∧ (f x = 0 → g x = 1) := by
  let v (x : X) := if ‖f x‖ = 1 then (f x)⁻¹ else 0
  have hv (x : X) : IsIntegral R (v x) := by
    apply B.small
    dsimp only [v]
    split_ifs with h <;> simp_all only [norm_inv,inv_one,norm_zero,zero_le_one,le_refl]
  obtain ⟨p,hm,hp⟩ := integral_fun hv
  have he (q : R[X]) : (fun x ↦ aeval (f x) q) ∈ H := by
    induction q using Polynomial.induction_on' with
    | add a b h k => simp only [map_add];exact H.add_mem h k
    | monomial n a =>
      simp only [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X]
      exact H.mul_mem (H.algebraMap_mem a) (H.pow_mem hf _)
  refine ⟨_,he p.reverse,fun x ↦ ?_⟩
  have e : aeval (f x) p.reverse = f x * aeval (f x) p.reverse.divX + 1 := by
    simpa only [map_add,map_mul,aeval_X,aeval_C,coeff_zero_reverse,hm.leadingCoeff,map_one] using
      (congrArg (aeval (f x)) (X_mul_divX_add p.reverse)).symm
  refine ⟨fun h ↦ ?_,fun h ↦ ?_,fun h ↦ by rw [e,h,zero_mul,zero_add]⟩
  · have hn : f x ≠ 0 := norm_ne_zero_iff.mp (by rw [h];exact one_ne_zero)
    letI := (isUnit_iff_ne_zero.mpr (inv_ne_zero hn)).invertible
    have hp' : aeval (f x)⁻¹ p = 0 := by
      have := congrArg (Pi.evalAlgHom R (fun _ : X ↦ L) x) hp
      rw [← aeval_def,← aeval_algHom_apply,map_zero] at this
      simpa [v,h] using this
    have hh := (eval₂_reverse_eq_zero_iff (algebraMap R L) (f x)⁻¹ p).mpr hp'
    rwa [invOf_eq_inv,inv_inv,← aeval_def] at hh
  · have le (q : R[X]) : ‖aeval (f x) q‖ ≤ 1 := by
      induction q using Polynomial.induction_on' with
      | add a b i j => rw [map_add];exact (norm_add_le_max _ _).trans (max_le i j)
      | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X,norm_mul,norm_pow]
        exact mul_le_one₀ (B.base a) (by positivity) (pow_le_one₀ (norm_nonneg _) h.le)
    rw [e,add_comm,dom,norm_one]
    rw [norm_one,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (le _)).trans_lt h

include B in
lemma cut_unit {f : X → L} (hf : f ∈ H) (h : ∀ x, ‖f x‖ ≤ 1) :
    {x | ‖f x‖ = 1}.indicator (1 : X → L) ∈ H := by
  obtain ⟨g,hg,e⟩ := cut B hf
  obtain ⟨u,hu,d⟩ := cut B hg
  suffices {x | ‖f x‖ = 1}.indicator (1 : X → L) = u from this.symm ▸ hu
  funext x
  simp only [Set.indicator_apply,Set.mem_setOf_eq,Pi.one_apply]
  split_ifs with k
  · exact ((d x).2.2 ((e x).1 k)).symm
  · exact ((d x).1 ((e x).2.1 ((h x).lt_of_ne k))).symm

/-- Two evaluations in the same piece cannot be distinguished by an idempotent. -/
def cell (H : Subalgebra R (X → L)) (x : X) : Set X :=
  {y | ∀ s : Set X, s.indicator (1 : X → L) ∈ H → (x ∈ s ↔ y ∈ s)}

def near (H : Subalgebra R (X → L)) (x : X) : Subalgebra R (X → L) where
  carrier := {f | ∃ g ∈ H, ∀ y ∈ cell H x, f y = g y}
  add_mem' := by
    rintro _ _ ⟨f,h,e⟩ ⟨g,k,d⟩
    exact ⟨_,H.add_mem h k,fun y hy ↦ congrArg₂ (· + ·) (e y hy) (d y hy)⟩
  mul_mem' := by
    rintro _ _ ⟨f,h,e⟩ ⟨g,k,d⟩
    exact ⟨_,H.mul_mem h k,fun y hy ↦ congrArg₂ (· * ·) (e y hy) (d y hy)⟩
  algebraMap_mem' r := ⟨_,H.algebraMap_mem r,fun _ _ ↦ rfl⟩

omit [IsUltrametricDist L] [Finite X] in
lemma mem_cell (x : X) : x ∈ cell H x := fun _ _ ↦ Iff.rfl

omit [IsUltrametricDist L] in
lemma cell_mem (x : X) : (cell H x).indicator (1 : X → L) ∈ H := by
  letI := Fintype.ofFinite (Set X)
  let I (s : Set X) := s.indicator (1 : X → L)
  let g (s : Set X) := if I s ∈ H then (if x ∈ s then I s else 1 - I s) else 1
  have hg (s) : g s ∈ H := by
    unfold g
    split_ifs with h <;> first | exact h | exact H.sub_mem H.one_mem h | exact H.one_mem
  have e : (cell H x).indicator (1 : X → L) = ∏ s, g s := by
    funext y
    rw [Finset.prod_apply,Set.indicator_apply,Pi.one_apply]
    split_ifs with h
    · symm;apply Finset.prod_eq_one
      intro s _
      unfold g
      split_ifs with k hx
      · exact (Set.indicator_eq_one_iff_mem _).mpr ((h s k).mp hx)
      · have hy := mt (h s k).mpr hx
        simp [I,hy]
      · rfl
    · change ¬ ∀ s : Set X, I s ∈ H → (x ∈ s ↔ y ∈ s) at h
      push Not at h
      obtain ⟨s,hs,hn⟩ := h
      symm;apply Finset.prod_eq_zero (Finset.mem_univ s)
      by_cases hx : x ∈ s
      · have hy : y ∉ s := by tauto
        rw [show g s = I s by simp [g,hs,hx]]
        exact Set.indicator_of_notMem hy _
      · have hy : y ∈ s := by tauto
        rw [show g s = 1-I s by simp [g,hs,hx]]
        simp [I,hy]
  rw [e]
  exact H.prod_mem (fun s _ ↦ hg s)

omit [IsUltrametricDist L] in
lemma paste {f : X → L} (hf : ∀ x, f ∈ near H x) : f ∈ H := by
  let good (s : Set X) := s.indicator (1 : X → L) ∈ H ∧ s.indicator f ∈ H
  have h (t : Finset X) : good (⋃ x ∈ t, cell H x) := by
    induction t using Finset.induction_on with
    | empty => simp [good]; exact H.zero_mem
    | insert x t _ ih =>
      rw [Finset.set_biUnion_insert]
      obtain ⟨g,hg,e⟩ := hf x
      let s := cell H x
      let u := ⋃ z ∈ t, cell H z
      have add (a b : X → L) (ha : a ∈ H) (hb : u.indicator b ∈ H)
          (he : ∀ y ∈ s, b y = a y) : (s ∪ u).indicator b ∈ H := by
        have ee : (s ∪ u).indicator b = s.indicator 1 * a + (1-s.indicator 1) * u.indicator b := by
          funext y
          by_cases h : y ∈ s
          · simp [h,he y h]
          · simp [Set.indicator_apply,h]
        rw [ee]
        exact H.add_mem (H.mul_mem (cell_mem x) ha) (H.mul_mem (H.sub_mem H.one_mem (cell_mem x)) hb)
      exact ⟨add 1 1 H.one_mem ih.1 (fun _ _ ↦ rfl),add g f hg ih.2 e⟩
  letI := Fintype.ofFinite X
  have hu : (⋃ x ∈ (Finset.univ : Finset X), cell H x) = Set.univ := by
    ext y; simp only [Set.mem_iUnion,Set.mem_univ,iff_true];exact ⟨y,Finset.mem_univ _,mem_cell _⟩
  simpa only [hu,Set.indicator_univ] using (h Finset.univ).2

omit [Finite X] [IsUltrametricDist L] in
lemma near_congr {x : X} {f g : X → L} (hg : g ∈ near H x)
    (h : ∀ y ∈ cell H x, f y = g y) : f ∈ near H x := by
  obtain ⟨u,hu,he⟩ := hg
  exact ⟨u,hu,fun y hy ↦ (h y hy).trans (he y hy)⟩

include B in
lemma local_unit {x : X} {f : X → L} (h : f ∈ near H x)
    (hle : ∀ y ∈ cell H x, ‖f y‖ ≤ 1) (he : ‖f x‖ = 1) :
    (∀ y ∈ cell H x, ‖f y‖ = 1) ∧ f⁻¹ ∈ near H x := by
  obtain ⟨g,hg,e⟩ := h
  let s := cell H x
  let a := s.indicator (1 : X → L)
  let z := a*g + (1-a)
  have ha : a ∈ H := cell_mem x
  have hz : z ∈ H := H.add_mem (H.mul_mem ha hg) (H.sub_mem H.one_mem ha)
  have eq (y) (hy : y ∈ s) : z y = f y := by simp [z,a,hy,e y hy]
  have eq' (y) (hy : y ∉ s) : z y = 1 := by simp [z,a,hy]
  have hl (y) : ‖z y‖ ≤ 1 := by
    by_cases hy : y ∈ s
    · rw [eq y hy];exact hle y hy
    · rw [eq' y hy,norm_one]
  have hu (y) : ‖z y‖ = 1 := by
    by_cases hy : y ∈ s
    · exact (hy _ (cut_unit B hz hl)).mp (show ‖z x‖ = 1 by rw [eq x (mem_cell _),he])
    · rw [eq' y hy,norm_one]
  have hi : z⁻¹ ∈ H := by
    apply Reciprocal.invert hz
    · funext y
      exact mul_inv_cancel₀ (norm_ne_zero_iff.mp ((hu y).trans_ne one_ne_zero))
    · apply integral_fun
      intro y
      exact B.small _ (by rw [Pi.inv_apply,norm_inv,hu,inv_one])
  exact ⟨fun y hy ↦ by rw [← eq y hy,hu],_,hi,fun y hy ↦ by rw [Pi.inv_apply,Pi.inv_apply,eq y hy]⟩

end
end Components

namespace Components
open IsUltrametricDist Real
noncomputable section
variable {L G : Type} [NormedField L] [IsUltrametricDist L] [AddCommGroup G]

open scoped Classical
open IntegralPoints
variable {R K X : Type} [CommRing R] [Field K] [Algebra R L] [Algebra K L]

def Level (K L : Type) [Field K] [NormedField L] [Algebra K L] (i : ℝ) :=
  ∃ c : K, ‖algebraMap K L c‖ = exp (-i)

def con (c : K) : X → L := fun _ ↦ algebraMap K L c

def Wt (_B : Base R K L) (S : Subalgebra R (X → L)) (f : X → L) (i : ℝ) :=
  ∃ c : K, ‖algebraMap K L c‖ = exp (-i) ∧ con c * f ∈ S

section
omit [IsUltrametricDist L]

variable {i j m : ℝ} {S : Subalgebra R (X → L)} {f g : X → L} {B : Base R K L}

lemma Level.zero : Level K L 0 := ⟨1,by simp⟩
lemma Level.add (h : Level K L i) (k : Level K L j) : Level K L (i+j) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a*b,by rw [map_mul,norm_mul,ha,hb,neg_add,exp_add]⟩
lemma Level.neg (h : Level K L i) : Level K L (-i) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a⁻¹,by rw [map_inv₀,norm_inv,ha,← exp_neg]⟩
lemma Level.sub (h : Level K L i) (k : Level K L j) : Level K L (i-j) := by
  rw [sub_eq_add_neg];exact h.add k.neg
lemma Level.max (h : Level K L i) (k : Level K L j) : Level K L (max i j) := by
  rcases le_total i j with l|l
  · rwa [max_eq_right l]
  · rwa [max_eq_left l]

lemma Wt.level (h : Wt B S f i) : Level K L i := h.imp (fun _ h ↦ h.1)

lemma Wt.smaller (h : Wt B S f i) {d : K} (hd : ‖algebraMap K L d‖ ≤ exp (-i)) :
    con d * f ∈ S := by
  obtain ⟨c,hc,h⟩ := h
  have hn := norm_ne_zero_iff.mp (hc.trans_ne (exp_pos _).ne')
  obtain ⟨r,hr⟩ := B.lift (d/c) (by
    rw [map_div₀,norm_div,hc,div_le_iff₀ (exp_pos _),one_mul];exact hd)
  have e : con d * f = algebraMap R (X → L) r * (con c * f) := by
    funext x
    change algebraMap K L d * f x = algebraMap R L r * (algebraMap K L c * f x)
    rw [hr,map_div₀,← mul_assoc,div_mul_cancel₀ _ hn]
  rw [e]
  exact S.mul_mem (S.algebraMap_mem r) h

lemma Wt.mem (h : Wt B S f i) (hi : i ≤ 0) : f ∈ S := by
  have he : con (1 : K) * f = f := by ext;simp [con]
  rw [← he];exact h.smaller (by rw [map_one,norm_one,one_le_exp_iff];linarith)

lemma Wt.of_mem (hf : f ∈ S) : Wt B S f 0 :=
  ⟨1,by simp,by simpa [show (con (1 : K) : X → L) = 1 by ext;simp [con]]⟩

lemma Wt.mul (h : Wt B S f i) (k : Wt B S g j) : Wt B S (f*g) (i+j) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,k⟩ := k
  refine ⟨a*b,by rw [map_mul,norm_mul,ha,hb,neg_add,exp_add],?_⟩
  rw [show (con (a*b) : X → L) = con a * con b by ext;simp [con],mul_mul_mul_comm]
  exact S.mul_mem h k

lemma Wt.pow (h : Wt B S f i) (n : ℕ) : Wt B S (f^n) (n*i) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul];exact Wt.of_mem S.one_mem
  | succ n ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul];exact ih.mul h

lemma Wt.neg (h : Wt B S f i) : Wt B S (-f) i := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,by rw [mul_neg];exact S.neg_mem h⟩

lemma Wt.add (h : Wt B S f i) (k : Wt B S g j)
    (hm : Level K L m) (hi : i ≤ m) (hj : j ≤ m) : Wt B S (f+g) m := by
  obtain ⟨d,hd⟩ := hm
  exact ⟨d,hd,by
    rw [mul_add]
    exact S.add_mem (h.smaller (hd.le.trans (exp_le_exp.mpr (neg_le_neg hi))))
      (k.smaller (hd.le.trans (exp_le_exp.mpr (neg_le_neg hj))))⟩

lemma Wt.sub (h : Wt B S f i) (k : Wt B S g j)
    (hm : Level K L m) (hi : i ≤ m) (hj : j ≤ m) : Wt B S (f-g) m := by
  rw [sub_eq_add_neg];exact h.add k.neg hm hi hj

lemma Wt.const (S : Subalgebra R (X → L)) (c : K)
    (hc : ‖algebraMap K L c‖ = exp i) : Wt B S (con c) i := by
  have hn := norm_ne_zero_iff.mp (hc.trans_ne (exp_pos _).ne')
  refine ⟨c⁻¹,by rw [map_inv₀,norm_inv,hc,exp_neg],?_⟩
  rw [show (con c⁻¹ * con c : X → L) = 1 by ext;simp [con,hn]]
  exact S.one_mem
end

variable {i j m : ℝ} {H : Subalgebra R (X → L)} {x : X}
  {f g : X → L} {B : Base R K L} [Finite X]

omit [IsUltrametricDist L] [Finite X] in
lemma Wt.congr (h : Wt B (near H x) f i)
    (e : ∀ y ∈ cell H x, g y = f y) (k : i = j) : Wt B (near H x) g j := by
  subst j
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,near_congr h (fun y hy ↦ by simp only [Pi.mul_apply,e y hy])⟩

lemma Wt.unit (h : Wt B (near H x) f i) (hl : ∀ y ∈ cell H x, ‖f y‖ ≤ exp i)
    (he : ‖f x‖ = exp i) :
    (∀ y ∈ cell H x, ‖f y‖ = exp i) ∧ Wt B (near H x) f⁻¹ (-i) := by
  obtain ⟨c,hc,h⟩ := h
  have eq (y) : ‖(con c * f : X → L) y‖ = ‖f y‖ / exp i := by
    rw [Pi.mul_apply,norm_mul,con,hc,exp_neg,mul_comm,div_eq_mul_inv]
  obtain ⟨u,d⟩ := local_unit B h
    (fun y hy ↦ by rw [eq,div_le_iff₀ (exp_pos _),one_mul];exact hl y hy)
    (by rw [eq,he,div_self (exp_pos _).ne'])
  refine ⟨fun y hy ↦ ?_,c⁻¹,by rw [map_inv₀,norm_inv,hc,← exp_neg],?_⟩
  · simpa only [eq,div_eq_iff (exp_pos _).ne',one_mul] using u y hy
  · rw [show (con c⁻¹ * f⁻¹ : X → L) = (con c * f)⁻¹ by ext;simp [con,mul_comm]]
    exact d

lemma Wt.divide (h : Wt B (near H x) (f*g) i) (k : Wt B (near H x) g j)
    (he : ∀ y ∈ cell H x, ‖g y‖ = exp j) :
    Wt B (near H x) f (i-j) := by
  have hv := (k.unit (fun y hy ↦ (he y hy).le) (he _ (mem_cell _))).2
  refine (h.mul hv).congr ?_ (sub_eq_add_neg _ _).symm
  intro y hy
  rw [Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,
    mul_inv_cancel_right₀ (norm_ne_zero_iff.mp ((he y hy).trans_ne (exp_pos _).ne'))]

end
end Components

namespace Components
open IsUltrametricDist Real
noncomputable section
variable {L G : Type} [NormedField L] [IsUltrametricDist L] [AddCommGroup G]

open scoped Classical
open IntegralPoints
variable {R K X : Type} [CommRing R] [Field K] [Algebra R L] [Algebra K L] [CharZero L]

namespace Law

structure Chart (C : Law G L) (B : Base R K L) (H : Subalgebra R (X → L))
    (w : X) (x : X → G) (i : ℝ) : Prop where
  fixed : ∀ t ∈ cell H w, C.h (x t) = i
  u : Wt B (near H w) (C.u ∘ x) i
  r : Wt B (near H w) (C.r ∘ x) i

structure Model (C : Law G L) (K : Type) [Field K] [Algebra K L] : Prop where
  A : ∃ a : K, algebraMap K L a = C.A
  B : ∃ b : K, algebraMap K L b = C.B
  lt : ∀ x, C.h x < C.b
  level : ∀ x, Level K L (C.h x)

variable {C : Law G L} {B : Base R K L} {H : Subalgebra R (X → L)}
  {w : X} {x y : X → G} {i j : ℝ} (M : Model C K)
local notation "W" => Wt B (near H w)
local notation "a₀" => (fun _ : X ↦ C.A)
local notation "b₀" => (fun _ : X ↦ C.B)
local notation "U" x:max => (C.u ∘ x)
local notation "V" x:max => (C.r ∘ x)
local notation "δ" => (1 - b₀ * U x * U y : X → L)

omit [IsUltrametricDist L] [CharZero L] in
lemma Chart.neg (q : Chart C B H w x i) : Chart C B H w (-x) i :=
  ⟨fun t ht ↦ by rw [Pi.neg_apply,C.hneg,q.fixed t ht],
    q.u.congr (fun t _ ↦ C.neg _) rfl,
    q.r.neg.congr (fun t _ ↦ C.neg' _) rfl⟩

omit [IsUltrametricDist L] [CharZero L] in
lemma Chart.idx (q : Chart C B H w x i) : C.h (x w) = i := q.fixed w (mem_cell _)

include M in
omit [IsUltrametricDist L] [CharZero L] in
lemma coeffs : W a₀ 0 ∧ W b₀ (-C.b) := by
  obtain ⟨a,ha⟩ := M.A
  obtain ⟨b,hb⟩ := M.B
  rw [← ha,← hb]
  exact ⟨Wt.const _ a (by rw [ha,C.hA,exp_zero]),Wt.const _ b (by rw [hb,C.hB])⟩

include M in
lemma denominator (q : Chart C B H w x i) (s : Chart C B H w y j) :
    W δ (max 0 (i+j-C.b)) ∧
    ∀ t ∈ cell H w, ‖D C.B (C.u (x t)) (C.u (y t))‖ = exp (max 0 (i+j-C.b)) := by
  have hb := (coeffs (B := B) (H := H) (w := w) M).2
  have l := (q.u.level.add s.u.level).add hb.level
  rw [← sub_eq_add_neg] at l
  refine ⟨(Wt.of_mem (near H w).one_mem).sub ((hb.mul q.u).mul s.u)
    (Level.zero.max l) (le_max_left ..) ?_,fun t ht ↦ ?_⟩
  · exact le_trans (by linarith : -C.b+i+j ≤ i+j-C.b) (le_max_right ..)
  rw [C.den M.lt,k,q.fixed t ht,s.fixed t ht]

omit [IsUltrametricDist L] [CharZero L] in
lemma j_bound {a b u v : X → L} {d m : ℝ}
    (ha : W a 0) (hb : W b (-d)) (hu : W u i) (hv : W v j)
    (hi : 0 ≤ i) (hil : i ≤ d) (hm : Level K L m) (hm0 : 0 ≤ m) (hm' : i+j-d ≤ m) :
    W (1+2*a*u+3*b*u^2+b*u*v*(3+2*a*u+b*u^2)) (i+m) := by
  have h1 : W 1 0 := Wt.of_mem (near H w).one_mem
  have h2 : W 2 0 := Wt.of_mem (by simp)
  have h3 : W 3 0 := Wt.of_mem (by simp)
  have h4 := (h2.mul ha).mul hu
  have h5 := hu.pow 2
  rw [Nat.cast_ofNat] at h5
  have h6 := ((h1.add h4 hu.level hi (by linarith)).add ((h3.mul hb).mul h5)
    hu.level le_rfl (by linarith))
  have h7 := ((h3.add h4 hu.level hi (by linarith)).add (hb.mul h5)
    hu.level le_rfl (by linarith))
  exact h6.add (((hb.mul hu).mul hv).mul h7) (hu.level.add hm) (by linarith) (by linarith)

variable [Finite X]

set_option maxHeartbeats 600000 in
include M in
lemma rough (q : Chart C B H w x i) (s : Chart C B H w y j) :
    W (U (x+y)) (fold C.b (i+j)) ∧ W (V (x+y)) (fold C.b (i+j)) := by
  obtain ⟨ha,hb⟩ := coeffs (B := B) (H := H) (w := w) M
  have hi := (C.hn (x w)).trans_eq q.idx
  have hj := (C.hn (y w)).trans_eq s.idx
  have hil := q.idx.symm.trans_lt (M.lt _)
  have hjl := s.idx.symm.trans_lt (M.lt _)
  let m := max 0 (i+j-C.b)
  have hm : 0 ≤ m := le_max_left ..
  have hm' : i+j-C.b ≤ m := le_max_right ..
  have hm1 : m ≤ i := max_le hi (by linarith)
  have hm2 : m ≤ j := max_le hj (by linarith)
  obtain ⟨hd,he⟩ := denominator M q s
  have h1 : W 1 0 := Wt.of_mem (near H w).one_mem
  have h2 : W 2 0 := Wt.of_mem (by simp)
  have hv := h1.add ((hb.mul q.u).mul s.u) hd.level hm (by linarith)
  have hu := q.u.add s.u (q.u.level.max s.u.level) (le_max_left ..) (le_max_right ..)
  have hl := q.u.level.add s.u.level
  have dn (n : ℕ) (t) (ht : t ∈ cell H w) : ‖(δ^n) t‖ = exp (n*m) := by
    rw [Pi.pow_apply,norm_pow,Real.exp_nat_mul];exact congrArg (· ^ n) (he t ht)
  constructor
  · have h := ((hu.mul hv).add (((h2.mul ha).mul q.u).mul s.u) hl
      (by rw [← le_sub_iff_add_le];exact max_le (by linarith) (by linarith)) (by linarith)).add
      ((h2.mul q.r).mul s.r) hl le_rfl (by linarith)
    have g : W (U (x+y) * δ^2) (i+j) := h.congr (fun t _ ↦ C.add _ _) rfl
    exact (g.divide (hd.pow 2) (dn 2)).congr (fun _ _ ↦ rfl) (by rw [Nat.cast_ofNat];rfl)
  · have j₁ := j_bound ha hb s.u q.u hj hjl.le hd.level hm (by linarith)
    have j₂ := j_bound ha hb q.u s.u hi hil.le hd.level hm hm'
    have h := (q.r.mul j₁).add (s.r.mul j₂) (hl.add hd.level) (by linarith) (by linarith)
    have g : W (V (x+y) * δ^3) (i+j+m) := h.congr (fun t _ ↦ C.add' _ _) rfl
    exact (g.divide (hd.pow 3) (dn 3)).congr (fun _ _ ↦ rfl)
      (by rw [Nat.cast_ofNat];change i+j+m-3*m = i+j-2*m;ring)

include M in
omit [Finite X] in
lemma pair_depth (q : Chart C B H w x i) (s : Chart C B H w y j)
    (h : j ≤ i) (t) (ht : t ∈ cell H w) :
    (C.h ((x+y) t) = fold C.b (i+j) ∧ C.h ((x+ -y) t) = i-j) ∨
    (C.h ((x+ -y) t) = fold C.b (i+j) ∧ C.h ((x+y) t) = i-j) := by
  have e := C.unordered M.lt (x t) (y t)
  rw [q.fixed t ht,s.fixed t ht,abs_of_nonneg (sub_nonneg.mpr h)] at e
  exact e

set_option maxHeartbeats 600000 in
include M in
lemma orient (q : Chart C B H w x i) (s : Chart C B H w y j) (h : j ≤ i) (hj : 0 < j)
    (he : C.h ((x+y) w) = fold C.b (i+j)) :
    Chart C B H w (x+y) (fold C.b (i+j)) ∧ Chart C B H w (x+ -y) (i-j) := by
  let m := max 0 (i+j-C.b)
  let l := fold C.b (i+j)
  have el : l = i+j-2*m := rfl
  have hi := q.idx.symm.trans_lt (M.lt _)
  have hm : m < j := max_lt hj (by linarith)
  have hm' : i+j-C.b ≤ m := le_max_right ..
  have hp : 0 < l := by linarith
  have lt : i-j < l := by linarith
  obtain ⟨hu,hr⟩ := rough M q s
  have hl (t) (ht : t ∈ cell H w) : ‖(U (x+y)) t‖ ≤ exp l := by
    apply (C.ub _).trans
    apply exp_le_exp.mpr
    rcases pair_depth M q s h t ht with e|e
    · exact e.1.le
    · exact e.2.le.trans lt.le
  have e : ‖(U (x+y)) w‖ = exp l := (C.ue (hp.trans_eq he.symm)).trans (congrArg exp he)
  have eq := (hu.unit hl e).1
  have hh (t) (ht : t ∈ cell H w) : C.h ((x+y) t) = l := depth_of (eq t ht) hp.le
  refine ⟨⟨hh,hu,hr⟩,?_⟩
  have low (t) (ht : t ∈ cell H w) : C.h ((x+ -y) t) = i-j := by
    rcases pair_depth M q s h t ht with e|e
    · exact e.2
    · exact (lt.ne (e.2.symm.trans (hh t ht))).elim
  obtain ⟨hd,dd⟩ := denominator M q s
  have dn (n : ℕ) (t) (ht : t ∈ cell H w) : ‖(δ^n) t‖ = exp (n*m) := by
    rw [Pi.pow_apply,norm_pow,Real.exp_nat_mul];exact congrArg (· ^ n) (dd t ht)
  have diff := q.u.sub s.u q.u.level le_rfl h
  have prod : W (U (x+ -y) * U (x+y) * δ^2) (2*i) := by
    refine (diff.pow 2).congr ?_ (by norm_num)
    intro t _
    rw [mul_comm (U (x+ -y))]
    exact (C.symm _ _).2
  have hlow : W (U (x+ -y)) (i-j) := by
    refine ((prod.divide (hd.pow 2) (dn 2)).divide hu eq).congr (fun _ _ ↦ rfl) ?_
    rw [Nat.cast_ofNat];change 2*i-2*m-l = _;linarith
  refine ⟨low,hlow,?_⟩
  have hb := (coeffs (B := B) (H := H) (w := w) M).2
  have h1 : W 1 0 := Wt.of_mem (near H w).one_mem
  have h2 : W 2 0 := Wt.of_mem (by simp)
  have hsq := s.u.pow 2
  rw [Nat.cast_ofNat] at hsq
  have h3 := h1.sub (hb.mul hsq) hd.level (le_max_left ..) (by linarith)
  have hc : W ((V (x+y) * U (x+ -y) + U (x+y) * V (x+ -y)) * δ^3) (0+i+i+m) :=
    (((h2.mul q.r).mul diff).mul h3).congr (fun t _ ↦ C.cross M.lt _ _) rfl
  have hc' := hc.divide (hd.pow 3) (dn 3)
  have hd' := hr.mul hlow
  have h4 := hc'.sub hd' hd'.level (by
    rw [Nat.cast_ofNat];change 0+i+i+m-3*m ≤ l+(i-j);linarith) le_rfl
  have h5 : W (V (x+ -y) * U (x+y)) (l+(i-j)) :=
    h4.congr (fun _ _ ↦ by rw [add_sub_cancel_left,mul_comm]) rfl
  exact (h5.divide hu eq).congr (fun _ _ ↦ rfl) (by change l+(i-j)-l = _;ring)

include M in
lemma sum_chart (q : Chart C B H w x i) (s : Chart C B H w y j) :
    Chart C B H w (x+y) (C.h ((x+y) w)) := by
  wlog h : j ≤ i generalizing x y i j
  · rw [add_comm]; exact this s q (le_of_not_ge h)
  rcases ((C.hn _).trans_eq s.idx).eq_or_lt with hj|hj
  · have hl : fold C.b (i+j) = i-j := by
      rw [← hj,add_zero,sub_zero,fold_lo (q.idx.symm.trans_lt (M.lt _)).le]
    have e (t) (ht : t ∈ cell H w) : C.h ((x+y) t) = fold C.b (i+j) := by
      rcases pair_depth M q s h t ht with e|e
      · exact e.1
      · exact e.2.trans hl.symm
    rw [e w (mem_cell _)]
    exact ⟨e,(rough M q s).1,(rough M q s).2⟩
  rcases pair_depth M q s h w (mem_cell _) with e|e
  · rw [e.1];exact (orient M q s h hj e.1).1
  · rw [e.2]
    simpa only [neg_neg] using (orient M q s.neg h hj e.1).2

def mark (C : Law G L) (i : G) : G → L := {z | C.h z = C.h i}.indicator 1

def scaled (C : Law G L) (c : ℝ → K) (f : G → L) (z : G) : L :=
  algebraMap K L (c (C.h z)) * f z

omit [IsUltrametricDist L] [CharZero L] [Finite X] in
lemma project (c : ℝ → K) (hc : ∀ i : G, ‖algebraMap K L (c (C.h i))‖ = exp (-C.h i))
    (hd : ∀ i, C.mark i ∘ x ∈ H)
    (hu : C.scaled c C.u ∘ x ∈ H) (hr : C.scaled c C.r ∘ x ∈ H) (B : Base R K L)
    (w : X) : Chart C B H w x (C.h (x w)) := by
  have e (t) (ht : t ∈ cell H w) : C.h (x t) = C.h (x w) := by
    let s := {t | C.h (x t) = C.h (x w)}
    have hs : s.indicator (1 : X → L) = C.mark (x w) ∘ x := by ext;simp [s,mark,Set.indicator_apply]
    exact (ht s (hs.symm ▸ hd _)).mp rfl
  have wt (f : G → L) (h : C.scaled c f ∘ x ∈ H) : Wt B (near H w) (f ∘ x) (C.h (x w)) :=
    ⟨_,hc (x w),_,h,fun t ht ↦ by simp only [Pi.mul_apply,con,Function.comp_apply,scaled,e t ht]⟩
  exact ⟨e,wt _ hu,wt _ hr⟩

omit [IsUltrametricDist L] [CharZero L] in
lemma project_out (c : ℝ → K) (hc : ∀ i : G, ‖algebraMap K L (c (C.h i))‖ = exp (-C.h i))
    (h : ∀ w, Chart C B H w x (C.h (x w))) :
    (∀ i, C.mark i ∘ x ∈ H) ∧ C.scaled c C.u ∘ x ∈ H ∧ C.scaled c C.r ∘ x ∈ H := by
  have sc (f : G → L) (hf : ∀ w, Wt B (near H w) (f ∘ x) (C.h (x w))) :
      C.scaled c f ∘ x ∈ H := by
    apply paste
    intro w
    exact near_congr ((hf w).smaller (hc (x w)).le)
      (fun t ht ↦ by simp only [Pi.mul_apply,con,Function.comp_apply,scaled,(h w).fixed t ht])
  refine ⟨fun i ↦ ?_,sc _ (fun w ↦ (h w).u),sc _ (fun w ↦ (h w).r)⟩
  apply paste
  intro w
  by_cases e : C.h (x w) = C.h i
  · exact near_congr (near H w).one_mem (fun t ht ↦ by simp [mark,(h w).fixed t ht,e])
  · exact near_congr (near H w).zero_mem (fun t ht ↦ by simp [mark,(h w).fixed t ht,e])

set_option maxHeartbeats 700000 in
include M in
omit [Finite X] in
/-- The absolute depths and the two coordinates rescaled at each depth
give an integral algebra stable under group addition and negation. -/
lemma integral [Finite G] (B : Base R K L) (τ : (L ≃ₐ[K] L) → G → G)
    (eg : ∀ (g : L ≃ₐ[K] L) z, ‖g z‖ = ‖z‖)
    (act : ∀ g z, C.u (τ g z) = g (C.u z) ∧ C.r (τ g z) = g (C.r z)) :
    IntegralCoordinates (L := L) R τ := by
  let c (a : ℝ) := if h : Level K L a then Classical.choose h else 0
  have hc (z : G) : ‖algebraMap K L (c (C.h z))‖ = exp (-C.h z) := by
    dsimp only [c];rw [dif_pos (M.level z)];exact Classical.choose_spec (M.level z)
  let u := C.scaled c C.u
  let r := C.scaled c C.r
  let S := insert u (insert r (Set.range C.mark))
  let A := Algebra.adjoin R S
  have hu : u ∈ A := Algebra.subset_adjoin (show u ∈ S by simp [S])
  have hr : r ∈ A := Algebra.subset_adjoin (show r ∈ S by simp [S])
  have hm (i) : C.mark i ∈ A := Algebra.subset_adjoin (show C.mark i ∈ S by simp [S])
  let T := products A
  have add (w : G × G) : Chart C B T w (Prod.fst + Prod.snd) (C.h (w.1 + w.2)) := by
    have fst (f) (hf : f ∈ A) : f ∘ (Prod.fst : G × G → G) ∈ T := by
      simpa [Function.comp_def] using product_mem hf A.one_mem
    have snd (f) (hf : f ∈ A) : f ∘ (Prod.snd : G × G → G) ∈ T := by
      simpa [Function.comp_def] using product_mem A.one_mem hf
    exact sum_chart M (project c hc (fun i ↦ fst _ (hm i)) (fst _ hu) (fst _ hr) B w)
      (project c hc (fun i ↦ snd _ (hm i)) (snd _ hu) (snd _ hr) B w)
  obtain ⟨dm,du,dr⟩ := project_out c hc add
  have eq (g z) : C.h (τ g z) = C.h z := by simp only [h,depth,(act g z).1,eg]
  have int (f : G → L) (z : G) (hf : ‖f z‖ ≤ exp (C.h z)) : IsIntegral R (C.scaled c f z) := by
    apply B.small
    rw [scaled,norm_mul,hc,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
    exact hf
  refine ⟨S,((Set.finite_range _).insert _).insert _,?_,?_⟩
  · intro a b he
    have e : C.h b = C.h a := by
      apply (Set.indicator_eq_one_iff_mem L (s := {z | C.h z = C.h a}) (i := b)).mp
      exact (he _ (show C.mark a ∈ S by simp [S])).symm.trans (by simp [mark])
    have hn := norm_ne_zero_iff.mp ((hc a).trans_ne (exp_pos _).ne')
    have f := he _ (show u ∈ S by simp [S])
    have g := he _ (show r ∈ S by simp [S])
    simp only [u,r,scaled,e] at f g
    exact C.sep _ _ (mul_left_cancel₀ hn f) (mul_left_cancel₀ hn g)
  rintro f (rfl|rfl|⟨i,rfl⟩)
  · refine ⟨fun z ↦ int _ z (C.ub z),fun g z ↦ ?_,?_,du⟩
    · simp only [u,scaled,eq,(act g z).1,map_mul,g.commutes]
    · rw [show (fun x ↦ u (-x)) = u by ext;simp [u,scaled,C.neg,C.hneg]];exact hu
  · refine ⟨fun z ↦ int _ z (C.rb z (M.lt z).le),fun g z ↦ ?_,?_,dr⟩
    · simp only [r,scaled,eq,(act g z).2,map_mul,g.commutes]
    · rw [show (fun x ↦ r (-x)) = -r by ext;simp [r,scaled,C.neg',C.hneg]];exact A.neg_mem hr
  · refine ⟨fun z ↦ ?_,fun g z ↦ ?_,?_,dm i⟩
    · simp only [mark,Set.indicator_apply,Pi.one_apply];split_ifs
      · exact isIntegral_one
      · exact isIntegral_zero
    · simp [mark,Set.indicator_apply,eq,apply_ite g]
    · rw [show (fun x ↦ C.mark i (-x)) = C.mark i by ext;simp [mark,Set.indicator_apply,C.hneg]]
      exact hm i

end Law

end
end Components

namespace Components
open IsUltrametricDist Real
noncomputable section
variable {L G : Type} [NormedField L] [IsUltrametricDist L] [AddCommGroup G]

open IntegralPoints TensorProduct
open scoped Classical
variable {R K : Type} [CommRing R] [Field K] [Algebra R L] [Algebra K L]
variable (B : Base R K L)

include B in
lemma integral_le {z : L} (h : IsIntegral R z) : ‖z‖ ≤ 1 := by
  by_contra! hz
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  letI := (isUnit_iff_ne_zero.mpr hn).invertible
  obtain ⟨p,hm,hp⟩ := h
  have h0 := (eval₂_reverse_eq_zero_iff (algebraMap R L) z p).mpr hp
  rw [invOf_eq_inv,← aeval_def] at h0
  have hi : ‖z⁻¹‖ < 1 := by rw [norm_inv];exact inv_lt_one_of_one_lt₀ hz
  have le (q : R[X]) : ‖aeval z⁻¹ q‖ ≤ 1 := by
    induction q using Polynomial.induction_on' with
    | add a b i j => rw [map_add];exact (norm_add_le_max _ _).trans (max_le i j)
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X,norm_mul,norm_pow]
      exact mul_le_one₀ (B.base a) (by positivity) (pow_le_one₀ (norm_nonneg _) hi.le)
  have e := congrArg (aeval z⁻¹) (X_mul_divX_add p.reverse)
  rw [map_add,map_mul,aeval_X,aeval_C,coeff_zero_reverse,hm.leadingCoeff,map_one,h0,
    add_eq_zero_iff_eq_neg] at e
  have eq := congrArg norm e
  rw [norm_mul,norm_neg,norm_one] at eq
  exact ((mul_le_of_le_one_right (norm_nonneg _) (le _)).trans_lt hi).ne eq

variable {H : Subalgebra R (G → L)} {d : ℝ} {x y : G}

include B in
omit [AddCommGroup G] in
lemma dist_alg {s : Set (G → L)} (hd : 0 ≤ d)
    (hb : ∀ f ∈ s, ∀ z, IsIntegral R (f z)) (h : ∀ f ∈ s, ‖f x-f y‖ ≤ d)
    (f) (hf : f ∈ Algebra.adjoin R s) : (∀ z, ‖f z‖ ≤ 1) ∧ ‖f x-f y‖ ≤ d := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf => exact ⟨fun z ↦ integral_le B (hb _ hf z),h f hf⟩
  | algebraMap r =>
    exact ⟨fun z ↦ B.base r,by change ‖algebraMap R L r - algebraMap R L r‖ ≤ d;simpa⟩
  | add f g _ _ i j =>
    refine ⟨fun z ↦ (norm_add_le_max _ _).trans (max_le (i.1 z) (j.1 z)),?_⟩
    simp only [Pi.add_apply,add_sub_add_comm]
    exact (norm_add_le_max _ _).trans (max_le i.2 j.2)
  | mul f g _ _ i j =>
    refine ⟨fun z ↦ by rw [Pi.mul_apply,norm_mul];exact mul_le_one₀ (i.1 z) (norm_nonneg _) (j.1 z),?_⟩
    rw [Pi.mul_apply,Pi.mul_apply,show f x*g x-f y*g y = (f x-f y)*g x+f y*(g x-g y) by ring]
    apply (norm_add_le_max _ _).trans
    rw [norm_mul,norm_mul]
    exact max_le ((mul_le_of_le_one_right (norm_nonneg _) (j.1 _)).trans i.2)
      ((mul_le_of_le_one_left (norm_nonneg _) (i.1 _)).trans j.2)

lemma translate_dist (h : ∀ f : H, (∀ z, ‖f.val z‖ ≤ 1) ∧ ‖f.val x-f.val y‖ ≤ d)
    (hd : 0 ≤ d) (f : G → L)
    (hf : (fun w : G × G ↦ f (w.1+w.2)) ∈ products H) (a : G) :
    ‖f (x+a) - f (y+a)‖ ≤ d := by
  obtain ⟨t,he⟩ := hf
  have hh (i j : G) : pair (ev H i) (ev H j) t = f (i+j) := congrFun he (i,j)
  rw [← hh,← hh]
  clear he hh
  induction t with
  | zero => simpa
  | add _ _ i j =>
    rw [map_add,map_add,add_sub_add_comm]
    exact (norm_add_le_max _ _).trans (max_le i j)
  | tmul u v =>
    change ‖u.val x*v.val a-u.val y*v.val a‖ ≤ d
    rw [← sub_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((h v).1 _)).trans (h u).2

lemma second_dist {a b : G} (h : ∀ f : H, ‖f.val x-f.val y‖ ≤ d)
    (h' : ∀ f : H, ‖f.val a-f.val b‖ ≤ d) (f : G → L)
    (hf : (fun w : G × G ↦ f (w.1+w.2)) ∈ products H) :
    ‖(f (x+a) - f (y+a)) - (f (x+b) - f (y+b))‖ ≤ d*d := by
  obtain ⟨t,he⟩ := hf
  have hh (i j : G) : pair (ev H i) (ev H j) t = f (i+j) := congrFun he (i,j)
  rw [← hh,← hh,← hh,← hh]
  clear he hh
  induction t with
  | zero => simp [mul_self_nonneg]
  | add _ _ i j =>
    rw [map_add,map_add,map_add,map_add,add_sub_add_comm,add_sub_add_comm,add_sub_add_comm]
    exact (norm_add_le_max _ _).trans (max_le i j)
  | tmul u v =>
    change ‖u.val x*v.val a-u.val y*v.val a-(u.val x*v.val b-u.val y*v.val b)‖ ≤ d*d
    rw [← sub_mul,← sub_mul,← mul_sub,norm_mul]
    exact mul_le_mul (h u) (h' v) (norm_nonneg _) ((norm_nonneg _).trans (h u))

set_option maxHeartbeats 600000 in
include B in
/-- In residue characteristic prime to p, an integral addition law separates
p-torsion already modulo the maximal ideal. Second differences are quadratic
in the largest coordinate difference. -/
lemma rigid {p : ℕ} (hp : ‖(p : L)‖ = 1) (ht : ∀ a : G, p • a = 0)
    {τ : (L ≃ₐ[K] L) → G → G} (hc : IntegralCoordinates R τ)
    (g : L ≃ₐ[K] L) (hg : ∀ z : L, IsIntegral R z → ‖g z-z‖ < 1) (y : G) : τ g y = y := by
  obtain ⟨s,hs,hsep,h⟩ := hc
  let x := τ g y
  by_contra hne
  obtain ⟨a,ha,hxy⟩ : ∃ a ∈ s, a x ≠ a y := by
    by_contra! h'
    exact hne (hsep _ _ h')
  obtain ⟨f,hf,hmax⟩ := hs.toFinset.exists_max_image (fun f ↦ ‖f x-f y‖) ⟨a,hs.mem_toFinset.mpr ha⟩
  let d := ‖f x-f y‖
  have hd : 0 < d := (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)).trans_le
    (hmax a (hs.mem_toFinset.mpr ha))
  have hf' := h f (hs.mem_toFinset.mp hf)
  have hd' : d < 1 := by
    unfold d x
    rw [hf'.2.1]
    exact hg _ (hf'.1 _)
  let H := Algebra.adjoin R s
  have bd : ∀ u : H, (∀ z, ‖u.val z‖ ≤ 1) ∧ ‖u.val x-u.val y‖ ≤ d :=
    fun u ↦ dist_alg B hd.le (fun u hu ↦ (h u hu).1)
      (fun a ha ↦ hmax a (hs.mem_toFinset.mpr ha)) _ u.property
  let t := x-y
  have step1 (z : G) (u : H) : ‖u.val (z+t)-u.val z‖ ≤ d := by
    have htz (b) (hb : b ∈ s) : ‖b (z+t)-b z‖ ≤ d := by
      simpa only [show x+(z-y) = z+t by unfold t;abel,show y+(z-y) = z by abel] using
        translate_dist bd hd.le b (h b hb).2.2.2 (z-y)
    exact (dist_alg B hd.le (fun u hu ↦ (h u hu).1) htz _ u.property).2
  have stepn (n : ℕ) (u : H) : ‖u.val (n • t)-u.val 0‖ ≤ d := by
    induction n with
    | zero => simpa using hd.le
    | succ n ih =>
      rw [succ_nsmul,← sub_add_sub_cancel _ (u.val (n • t))]
      exact (norm_add_le_max _ _).trans (max_le (step1 _ u) ih)
  have approx (n : ℕ) : ‖f (y+n • t)-f y-(n : L)*(f x-f y)‖ ≤ d*d := by
    induction n with
    | zero => simp [mul_self_nonneg]
    | succ n ih =>
      have e := second_dist (fun u ↦ (bd u).2) (stepn n) f hf'.2.2.2
      rw [add_zero,add_zero] at e
      rw [succ_nsmul,show y+(n • t+t) = x+n • t by unfold t;abel,Nat.cast_succ]
      rw [show f (x+n • t) - f y - ((n : L)+1)*(f x-f y) =
        (f (y+n • t)-f y-(n : L)*(f x-f y)) + (f (x+n • t)-f (y+n • t)-(f x-f y)) by ring]
      exact (norm_add_le_max _ _).trans (max_le ih e)
  have e := approx p
  rw [ht,add_zero,sub_self,zero_sub,norm_neg,norm_mul,hp,one_mul] at e
  exact (mul_lt_of_lt_one_right hd hd').not_ge e

end
end Components

namespace Components
open WeierstrassCurve
namespace Shift
section
variable {L : Type} [NormedField L] [CharZero L] {W : Affine L} (d : L)

/-- Move the pole of the reciprocal chart to the selected two-torsion
point. This lets the same formulas cover all three colliding pairs. -/
noncomputable def abscissa : W.Point → L
  | .zero => 0
  | .some x _ _ => (x-d)⁻¹

noncomputable def ordinate : W.Point → L
  | .zero => 0
  | .some x y _ => (y+x/2)/(x-d)^2

local notation "t" => abscissa d
local notation "r" => ordinate d

variable (h₁ : W.a₁ = 1) (h₃ : W.a₃ = 0) (h₆ : W.a₆ = 0)
variable (hd : d^3 + (W.a₂ + 1/4)*d^2 + W.a₄*d = 0)

include h₁ h₃ h₆ hd in
private lemma curve (P : W.Point) (hx : P ≠ 0 → t P ≠ 0) :
    r P ^ 2 = t P + (W.a₂ + 1/4 + 3*d) * t P ^ 2 +
      (W.a₄ + 2*(W.a₂ + 1/4)*d + 3*d^2) * t P ^ 3 := by
  rcases P with _ | ⟨x,y,h⟩
  · simp [abscissa,ordinate]
  have h0 : x-d ≠ 0 := by simpa [abscissa] using hx (Affine.Point.some_ne_zero h)
  have he := (Affine.equation_iff _ _).mp h.1
  rw [h₁,h₃,h₆] at he
  have e : (y+x/2)^2 = (x-d)^3 + (W.a₂+1/4+3*d)*(x-d)^2 +
      (W.a₄+2*(W.a₂+1/4)*d+3*d^2)*(x-d) := by linear_combination he + hd
  simp only [abscissa,ordinate,div_pow,e]
  field_simp

include h₁ h₃ in
private lemma neg_r (P : W.Point) : r (-P) = -r P := by
  rcases P with _ | ⟨x,y,h⟩
  · change (0 : L) = -0; rw [neg_zero]
  rw [Affine.Point.neg_some]
  simp only [ordinate, Affine.negY, h₁,h₃]
  ring

omit [CharZero L] in
private lemma neg_t (P : W.Point) : t (-P) = t P := by
  cases P <;> rfl

variable [DecidableEq L]

include h₁ h₃ h₆ hd in
private lemma chord_affine {x y u v : L} (h : W.Nonsingular x y) (k : W.Nonsingular u v)
    (hn : ¬ (x = u ∧ y = W.negY u v)) (hx : x-d ≠ 0) (hu : u-d ≠ 0)
    (hc : W.addX x u (W.slope x u y v)-d ≠ 0) :
    let P := Affine.Point.some x y h
    let Q := Affine.Point.some u v k
    let A := W.a₂ + 1/4 + 3*d
    let B := W.a₄ + 2*(W.a₂+1/4)*d + 3*d^2
    t (P+Q) * D B (t P) (t Q) ^ 2 = N A B (t P) (t Q) (r P) (r Q) ∧
      r (P+Q) * D B (t P) (t Q) ^ 3 =
        r P * J A B (t Q) (t P) + r Q * J A B (t P) (t Q) := by
  let l := W.slope x u y v
  let c := W.addX x u l
  let m := l + 1/2
  let n := y - l*x + m*d
  have hv : v = l * (u - x) + y := by
    by_cases e : x = u
    · have hy := Affine.Y_eq_of_Y_ne h.1 k.1 e (fun he ↦ hn ⟨e,he⟩)
      rw [e,sub_self,mul_zero,zero_add,hy]
    · unfold l
      rw [Affine.slope_of_X_ne e]
      field_simp [sub_ne_zero.mpr e]
      ring
  have he := Affine.addPolynomial_slope h.1 k.1 hn
  rw [Affine.addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective,
    h₁,h₃,h₆] at he
  have eb := congrArg Cubic.b he
  have ec := congrArg Cubic.c he
  have ed := congrArg Cubic.d he
  dsimp only at eb ec ed
  have hA : W.a₂ + 1/4 + 3*d = m^2-(x-d)-(u-d)-(c-d) := by
    dsimp only [m,c,l]; linear_combination eb
  have hB : W.a₄ + 2*(W.a₂+1/4)*d + 3*d^2 = (x-d)*(u-d)+(c-d)*((x-d)+(u-d))+2*m*n := by
    dsimp only [m,n,c,l]; linear_combination ec + 2*d*eb
  have hN : n^2 = (x-d)*(u-d)*(c-d) := by
    dsimp only [n,m,c,l]; linear_combination -ed - d*ec - d^2*eb + hd
  dsimp only
  rw [Affine.Point.add_some hn]
  simp only [abscissa,ordinate]
  have ey : y + x/2 = m*(x-d)+n := by dsimp only [m,n]; ring
  have ev : v + u/2 = m*(u-d)+n := by rw [hv]; dsimp only [m,n]; ring
  have ez : W.addY x u y l + c/2 = -m*(c-d)-n := by
    simp only [Affine.addY, Affine.negY, Affine.negAddY, h₁,h₃,c,m,n]
    ring
  rw [ey,ev,show W.addY x u y (W.slope x u y v) + W.addX x u (W.slope x u y v)/2 =
      -m*(c-d)-n from ez]
  exact Reciprocal.chord (x-d) (u-d) (c-d) m n _ _ hx hu hc hA hB hN

include h₁ h₃ h₆ hd in
private lemma addition (P Q : W.Point) (hp : P ≠ 0 → t P ≠ 0)
    (hq : Q ≠ 0 → t Q ≠ 0) (hs : P + Q ≠ 0 → t (P+Q) ≠ 0) :
    let A := W.a₂ + 1/4 + 3*d
    let B := W.a₄ + 2*(W.a₂+1/4)*d + 3*d^2
    t (P+Q) * D B (t P) (t Q) ^ 2 = N A B (t P) (t Q) (r P) (r Q) ∧
      r (P+Q) * D B (t P) (t Q) ^ 3 =
        r P * J A B (t Q) (t P) + r Q * J A B (t P) (t Q) := by
  rcases P with _ | ⟨x,y,h⟩
  · change t (0 + Q) * D _ 0 _ ^ 2 = N _ _ 0 _ 0 _ ∧
      r (0 + Q) * D _ 0 _ ^ 3 = 0 * J _ _ _ 0 + _ * J _ _ 0 _
    simp [D,N,J]
  rcases Q with _ | ⟨u,v,k⟩
  · change t (_ + (0 : W.Point)) * D _ _ 0 ^ 2 = N _ _ _ 0 _ 0 ∧
      r (_ + (0 : W.Point)) * D _ _ 0 ^ 3 = _ * J _ _ 0 _ + 0 * J _ _ _ 0
    simp [D,N,J]
  by_cases he : x = u ∧ y = W.negY u v
  · have e : Affine.Point.some u v k = -Affine.Point.some x y h := by
      exact eq_neg_of_add_eq_zero_right (Affine.Point.add_of_Y_eq he.1 he.2)
    have hc := curve d h₁ h₃ h₆ hd _ hp
    dsimp only
    rw [e, add_neg_cancel, neg_r d h₁ h₃, neg_t]
    simp only [N, abscissa, ordinate] at hc ⊢
    constructor
    · linear_combination 2 * hc
    · ring
  apply chord_affine d h₁ h₃ h₆ hd h k he
  · simpa [abscissa] using hp (Affine.Point.some_ne_zero h)
  · simpa [abscissa] using hq (Affine.Point.some_ne_zero k)
  · rw [Affine.Point.add_some he] at hs
    simpa [abscissa] using hs (Affine.Point.some_ne_zero _)

include h₁ h₃ h₆ hd in
private lemma avoids_two {n : ℕ} (ho : Odd n) (P : W.Point) (hp : (n : ℤ) • P = 0)
    (hne : P ≠ 0) : t P ≠ 0 ∧ r P ≠ 0 := by
  rcases P with _ | ⟨x,y,h⟩
  · exact (hne rfl).elim
  have hy : y ≠ W.negY x y := fun e ↦
    Reciprocal.odd_nonzero ho hne (Affine.Point.add_self_of_Y_eq e) hp
  rw [Affine.negY, h₁, h₃] at hy
  have hx : x-d ≠ 0 := by
    intro e
    have he := (Affine.equation_iff _ _).mp h.1
    rw [h₁,h₃,h₆,sub_eq_zero.mp e] at he
    have h0 : (y+d/2)^2 = 0 := by linear_combination he + hd
    apply hy
    rw [sub_eq_zero.mp e]
    linear_combination 2 * ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp h0)
  refine ⟨inv_ne_zero hx, div_ne_zero ?_ (pow_ne_zero 2 hx)⟩
  intro e
  apply hy
  linear_combination 2 * e

omit [CharZero L] in
private lemma separate {W : Affine L} (P Q : W.Point)
    (hp : P ≠ 0 → t P ≠ 0) (hq : Q ≠ 0 → t Q ≠ 0)
    (h : t P = t Q) (e : r P = r Q) : P = Q := by
  rcases P with _ | ⟨x,y,m⟩
  · by_contra hn
    exact hq (Ne.symm hn) h.symm
  rcases Q with _ | ⟨u,v,n⟩
  · exact (hp (Affine.Point.some_ne_zero m) h).elim
  have hx : x-d ≠ 0 := by simpa [abscissa] using hp (Affine.Point.some_ne_zero m)
  have : x = u := sub_left_inj.mp (inv_injective h)
  subst u
  rw [Affine.Point.some.injEq]
  exact ⟨rfl, add_right_cancel ((div_left_inj' (pow_ne_zero 2 hx)).mp e)⟩

end
end Shift

open Real IntegralPoints
open scoped Classical

section Scale

variable {G K L : Type} [AddCommGroup G] [Field K] [NormedField L] [CharZero L]
  [IsUltrametricDist L] [Algebra K L]

/-- If the length parameter is a p-th power in the value group, all the
scales needed by the addition formulas come from the base field. -/
lemma has_scales (C : Law G L) {p : ℕ} (ho : Odd p) (hp : 0 < p)
    (ht : ∀ x : G, p • x = 0) (d : K) (hd : ‖algebraMap K L d‖ ^ p = exp (-C.b))
    (x : G) : Level K L (C.h x) := by
  obtain ⟨m,hm⟩ := C.lattice x ho ht
  have hn : 0 ≤ m := by
    have h : 0 ≤ (m : ℝ) * (2*C.b) := hm ▸ mul_nonneg (Nat.cast_nonneg p) (C.hn x)
    exact_mod_cast nonneg_of_mul_nonneg_left h (mul_pos (by norm_num) C.bp)
  lift m to ℕ using hn
  push_cast at hm
  refine ⟨d^(m*2),?_⟩
  apply (pow_left_inj₀ (norm_nonneg _) (exp_pos _).le hp.ne').mp
  rw [map_pow,norm_pow,← pow_mul,mul_comm,pow_mul,hd,← Real.exp_nat_mul,← Real.exp_nat_mul]
  congr 1
  push_cast
  linarith

end Scale

section Local

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {R : Type} [CommRing R]

local notation "Ω" => AlgebraicClosure K

noncomputable local instance closureNorm : NormedField Ω := spectralNorm.normedField K Ω
noncomputable local instance closureAlg : NormedAlgebra K Ω := spectralNorm.normedAlgebra K Ω

omit [CharZero K] in
lemma ultra : IsUltrametricDist Ω := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one
  intro n
  rw [← map_natCast (algebraMap K Ω),norm_algebraMap']
  exact IsUltrametricDist.norm_natCast_le_one K n

attribute [local instance] ultra

set_option maxHeartbeats 800000 in
/-- A local criterion independent of the Fermat equation. In the completed
square cubic, d is a root, the shifted quadratic coefficient is a unit and
the norm of the shifted linear coefficient is the p-th power of a smaller
nonzero base norm. -/
lemma nodal_coordinates [Algebra R Ω] (base : Base R K Ω)
    (E : WeierstrassCurve K) [E.IsElliptic] (e₁ : E.a₁ = 1) (e₃ : E.a₃ = 0) (e₆ : E.a₆ = 0)
    (two : ‖(2 : K)‖ = 1) {p : ℕ} [Fact p.Prime] (ho : Odd p) (hp : 0 < p)
    (d s : K) (hs : 0 < ‖s‖) (hs' : ‖s‖ < 1)
    (hd : d^3 + (E.a₂ + 1/4)*d^2 + E.a₄*d = 0)
    (ha : ‖E.a₂ + 1/4 + 3*d‖ = 1)
    (hb : ‖E.a₄ + 2*(E.a₂+1/4)*d + 3*d^2‖ = ‖s‖^p) :
    IntegralCoordinates (L := Ω) R (fun g x ↦ E.galoisRep p hp g x) := by
  let F := E.map (algebraMap K Ω)
  let V := E.AbsoluteTorsion p
  haveI : Finite V := F.n_torsion_finite hp
  let z := algebraMap K Ω d
  have h₁ : F.a₁ = 1 := by simp [F,e₁]
  have h₃ : F.a₃ = 0 := by simp [F,e₃]
  have h₆ : F.a₆ = 0 := by simp [F,e₆]
  have hz : z^3+(F.a₂+1/4)*z^2+F.a₄*z = 0 := by
    simpa [z,F,map_ofNat] using congrArg (algebraMap K Ω) hd
  let A := F.a₂+1/4+3*z
  let B := F.a₄+2*(F.a₂+1/4)*z+3*z^2
  have ea : algebraMap K Ω (E.a₂+1/4+3*d) = A := by simp [A,F,z,map_ofNat]
  have eb : algebraMap K Ω (E.a₄+2*(E.a₂+1/4)*d+3*d^2) = B := by simp [B,F,z,map_ofNat]
  let b := -(p:ℝ)*log ‖s‖
  have bp : 0 < b := mul_pos_of_neg_of_neg (neg_lt_zero.mpr (by exact_mod_cast hp)) (log_neg hs hs')
  have ex : exp (-b) = ‖s‖^p := by rw [show -b = p*log ‖s‖ by unfold b;ring,exp_nat_mul,exp_log hs]
  have hA : ‖A‖ = 1 := by rw [← ea,norm_algebraMap',ha]
  have hB : ‖B‖ = exp (-b) := by rw [← eb,norm_algebraMap',hb,ex]
  have h2 : ‖(2 : Ω)‖ = 1 := by rw [← map_ofNat (algebraMap K Ω) 2,norm_algebraMap',two]
  let u (x : V) := Shift.abscissa z x.val
  let r (x : V) := Shift.ordinate z x.val
  have avoid (x : V) : x.val ≠ 0 → u x ≠ 0 ∧ r x ≠ 0 :=
    Shift.avoids_two z h₁ h₃ h₆ hz ho _ ((Submodule.mem_torsionBy_iff _ _).mp x.property)
  have hx (x : V) : x.val ≠ 0 → u x ≠ 0 := fun h ↦ (avoid x h).1
  have add (x y : V) := Shift.addition z h₁ h₃ h₆ hz _ _ (hx x) (hx y) (hx (x+y))
  let C : Law V Ω :=
    { A := A, B := B, b := b, u := u, r := r
      bp := bp, hB := hB, hA := hA, two := h2
      zero := rfl, zero' := rfl
      neg := fun x ↦ Shift.neg_t z x.val
      neg' := fun x ↦ Shift.neg_r z h₁ h₃ x.val
      sep := fun x y e f ↦ Subtype.ext (Shift.separate z _ _ (hx x) (hx y) e f)
      nz := fun x h ↦ (avoid x (fun e ↦ h (by unfold u;rw [e];rfl))).2
      eqn := fun x ↦ Shift.curve z h₁ h₃ h₆ hz _ (hx x)
      add := fun x y ↦ (add x y).1
      add' := fun x y ↦ (add x y).2 }
  have ht (x : V) : p • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]
  have M : Law.Model C K :=
    ⟨⟨_,ea⟩,⟨_,eb⟩,fun x ↦ C.strict x ho (ht x),
      has_scales C ho hp ht s (by rw [norm_algebraMap'];exact ex.symm)⟩
  apply Law.integral M base _ (fun g x ↦ (spectralNorm_eq_of_equiv g x).symm)
  rintro g ⟨_ | ⟨x,y,h⟩,_⟩
  · exact ⟨(map_zero g).symm,(map_zero g).symm⟩
  · change (g x-z)⁻¹ = g (x-z)⁻¹ ∧
      (g y+g x/2)/(g x-z)^2 = g ((y+x/2)/(x-z)^2)
    simp [z,g.commutes,map_ofNat]

end Local
end Components

namespace Components
open scoped Classical
open IntegralPoints
section LocalBase

variable (v : HeightOneSpectrum (𝓞 ℚ))

local notation "Kᵥ" => adicCompletion ℚ v
local notation "Lᵥ" => AlgebraicClosure Kᵥ
local notation "Oᵥ" => adicCompletionIntegers ℚ v

attribute [local instance] closureNorm closureAlg ultra

lemma localBase : Base Oᵥ Kᵥ Lᵥ where
  small _ h := isIntegral_of_spectralNorm_le_one h
  base x := by
    rw [IsScalarTower.algebraMap_apply Oᵥ Kᵥ Lᵥ,norm_algebraMap']
    exact Valued.toNormedField.norm_le_one_iff.mpr x.property
  lift x h := by
    rw [norm_algebraMap'] at h
    exact ⟨⟨x,Valued.toNormedField.norm_le_one_iff.mp h⟩,rfl⟩

lemma inertia_close {g : Field.absoluteGaloisGroup Kᵥ} (hg : g ∈ localInertiaGroup v)
    (z : Lᵥ) (hz : IsIntegral Oᵥ z) : ‖g z-z‖ < 1 := by
  let O := IntegralClosure Oᵥ Lᵥ
  let a : O := ⟨z,hz⟩
  have hm : g • a-a ∈ maximalIdeal O := AddSubgroup.mem_inertia.mp hg a
  have hn := (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hm))
  have he : IsIntegral Oᵥ (g z-z) := (g • a-a : O).property
  refine (integral_le (localBase v) he).lt_of_ne fun h ↦ hn ?_
  have he' : IsIntegral Oᵥ (g z-z)⁻¹ :=
    (localBase v).small _ (by rw [norm_inv,h,inv_one])
  apply IsUnit.of_mul_eq_one (⟨_,he'⟩ : O)
  exact Subtype.ext (mul_inv_cancel₀ (norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)))

lemma norm_of_unit {a : Oᵥ} (ha : IsUnit a) : ‖(a : Kᵥ)‖ = 1 := by
  have e := adicCompletionIntegers.isUnit_iff_valued_eq_one.mp ha
  exact le_antisymm (Valued.toNormedField.norm_le_one_iff.mpr e.le)
    (Valued.toNormedField.one_le_norm_iff.mpr e.ge)

end LocalBase

section Arith

variable {q : ℕ} (hq : q.Prime)
local notation "w" => hq.toHeightOneSpectrumRingOfIntegersRat
local notation "Kᵥ" => adicCompletion ℚ w

lemma norm_eq {z : ℤ} (h : ¬ (q : ℤ) ∣ z) : ‖(z : Kᵥ)‖ = 1 := by
  have e := norm_of_unit w ((local_unit_iff hq z).mpr h)
  rw [← map_intCast (algebraMap (adicCompletionIntegers ℚ w) Kᵥ)]
  exact e

lemma norm_lt {z : ℤ} (h : (q : ℤ) ∣ z) : ‖(z : Kᵥ)‖ < 1 := by
  let a := (z : adicCompletionIntegers ℚ w)
  have he : Valued.v (a : Kᵥ) ≠ 1 := fun e ↦ (local_unit_iff hq z).mp
    (adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr e) h
  rw [← map_intCast (algebraMap (adicCompletionIntegers ℚ w) Kᵥ)]
  exact Valued.toNormedField.norm_lt_one_iff.mpr (a.property.lt_of_ne he)

lemma norm_two (h : q ≠ 2) : ‖(2 : Kᵥ)‖ = 1 := by
  have e : ¬ (q : ℤ) ∣ ((2 : ℕ) : ℤ) := by
    rw [Int.ofNat_dvd,Nat.prime_dvd_prime_iff_eq hq Nat.prime_two];exact h
  simpa using norm_eq hq e

attribute [local instance] closureNorm closureAlg ultra

set_option maxHeartbeats 800000 in
/-- At each bad odd place the colliding roots have separation a p-th
power times a unit. Shift by a^p/4 exactly in the case q divides c. -/
lemma bad_coordinates (h2 : q ≠ 2) (hb : (q : ℤ) ∣ P.a*P.b*P.c) :
    haveI : Fact P.p.Prime := ⟨P.pp⟩
    let E := P.freyCurve.map (algebraMap ℚ Kᵥ)
    IntegralCoordinates (L := AlgebraicClosure Kᵥ) (adicCompletionIntegers ℚ w)
      (fun g x ↦ E.galoisRep P.p P.hppos g x) := by
  letI : Fact P.p.Prime := ⟨P.pp⟩
  let E := P.freyCurve.map (algebraMap ℚ Kᵥ)
  have h₁ : E.a₁ = 1 := map_one _
  have h₃ : E.a₃ = 0 := map_zero _
  have h₆ : E.a₆ = 0 := map_zero _
  have h₄ : E.a₄ = -((P.a : Kᵥ)^P.p)*P.b^P.p/16 := by
    simp [E,FreyPackage.freyCurve,map_ofNat]
  have hA : E.a₂ + 1/4 = ((P.b : Kᵥ)^P.p-P.a^P.p)/4 := by
    simp [E,FreyPackage.freyCurve,map_ofNat];ring
  have ht := norm_two hq h2
  have hn : ‖(4 : Kᵥ)‖ = 1 := by rw [show (4 : Kᵥ) = 2^2 by norm_num,norm_pow,ht,one_pow]
  have hn' : ‖(16 : Kᵥ)‖ = 1 := by rw [show (16 : Kᵥ) = 4^2 by norm_num,norm_pow,hn,one_pow]
  have hp := Nat.prime_iff_prime_int.mp hq
  rcases hp.dvd_mul.mp hb with h|h
  · have he : ¬(q : ℤ) ∣ P.b^P.p-P.a^P.p := by
      intro he
      have hd : (q : ℤ) ∣ P.a ∧ (q : ℤ) ∣ P.b := by
        rcases hp.dvd_mul.mp h with ha|ha
        · exact ⟨ha,hp.dvd_of_dvd_pow ((dvd_sub_left (dvd_pow ha P.hp0)).mp he)⟩
        · exact ⟨hp.dvd_of_dvd_pow ((dvd_sub_right (dvd_pow ha P.hp0)).mp he),ha⟩
      exact hp.not_dvd_one (P.hgcdab ▸ dvd_gcd hd.1 hd.2)
    apply nodal_coordinates (localBase w) E h₁ h₃ h₆ ht P.hp_odd P.hppos
      0 ((P.a*P.b : ℤ) : Kᵥ) (norm_pos_iff.mpr (Int.cast_ne_zero.mpr (mul_ne_zero P.ha0 P.hb0)))
      (norm_lt hq h)
    · ring
    · rw [hA,mul_zero,add_zero,norm_div,hn,div_one]
      simpa only [Int.cast_sub,Int.cast_pow] using norm_eq hq he
    · rw [h₄,mul_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,add_zero,add_zero,
        norm_div,hn',div_one,neg_mul,norm_neg,← mul_pow,norm_pow,Int.cast_mul]
  · have ha : ¬(q : ℤ) ∣ P.a := fun ha ↦ hp.not_dvd_one (P.hgcdac ▸ dvd_gcd ha h)
    have he : ¬(q : ℤ) ∣ P.c^P.p+P.a^P.p := by
      rw [dvd_add_right (dvd_pow h P.hp0),hp.dvd_pow_iff_dvd P.hp0];exact ha
    have hf : (P.a : Kᵥ)^P.p + (P.b : Kᵥ)^P.p = (P.c : Kᵥ)^P.p := by exact_mod_cast P.hFLT
    apply nodal_coordinates (localBase w) E h₁ h₃ h₆ ht P.hp_odd P.hppos
      ((P.a : Kᵥ)^P.p/4) ((P.a*P.c : ℤ) : Kᵥ)
      (norm_pos_iff.mpr (Int.cast_ne_zero.mpr (mul_ne_zero P.ha0 P.hc0)))
      (norm_lt hq (dvd_mul_of_dvd_right h _))
    · rw [hA,h₄];ring
    · rw [hA,show ((P.b : Kᵥ)^P.p-P.a^P.p)/4+3*((P.a : Kᵥ)^P.p/4) =
        ((P.c : Kᵥ)^P.p+P.a^P.p)/4 by rw [← hf];ring,norm_div,hn,div_one]
      simpa only [Int.cast_add,Int.cast_pow] using norm_eq hq he
    · rw [show E.a₄+2*(E.a₂+1/4)*((P.a : Kᵥ)^P.p/4)+3*((P.a : Kᵥ)^P.p/4)^2 =
        ((P.a : Kᵥ)*P.c)^P.p/16 by rw [hA,h₄,mul_pow,← hf];ring,
        norm_div,hn',div_one,norm_pow,Int.cast_mul]

set_option maxHeartbeats 600000 in
lemma bad_fixed (h2 : q ≠ 2) (hne : q ≠ P.p) (hb : (q : ℤ) ∣ P.a*P.b*P.c) :
    haveI : Fact P.p.Prime := ⟨P.pp⟩
    let E := P.freyCurve.map (algebraMap ℚ Kᵥ)
    ∀ g ∈ localInertiaGroup w, ∀ x, E.galoisRep P.p P.hppos g x = x := by
  letI : Fact P.p.Prime := ⟨P.pp⟩
  have hp : ‖(P.p : AlgebraicClosure Kᵥ)‖ = 1 := by
    have h : ¬ (q : ℤ) ∣ (P.p : ℤ) := by
      rw [Int.ofNat_dvd,Nat.prime_dvd_prime_iff_eq hq P.pp];exact hne
    rw [← map_natCast (algebraMap Kᵥ (AlgebraicClosure Kᵥ)),norm_algebraMap']
    simpa only [Int.cast_natCast] using norm_eq hq h
  let E := P.freyCurve.map (algebraMap ℚ Kᵥ)
  have ht (x : E.AbsoluteTorsion P.p) : P.p • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod P.p),ZMod.natCast_self,zero_smul]
  exact fun g hg ↦ rigid (localBase w) hp ht (bad_coordinates P hq h2 hb) g (inertia_close w hg)

end Arith
end Components

section Determinant

variable {p : ℕ} [hp : Fact p.Prime]

private lemma first_digit (a : ℤ_[p]) :
    (a.toZModPow 1).val = a.toZMod.val := by
  rw [PadicInt.val_toZMod_eq_zmodRepr]
  symm
  apply PadicInt.zmodRepr_unique
  · simpa only [pow_one] using (a.toZModPow 1).val_lt
  · rw [PadicInt.maximalIdeal_eq_span_p, ← pow_one (p : ℤ_[p]),
      ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val,
      sub_self]

local notation "μ" => Additive (rootsOfUnity p (AlgebraicClosure ℚ))

variable {V : Type} [AddCommGroup V] [Module (ZMod p) V]

/-- Only nontriviality is needed, in addition to alternation, bilinearity and
Galois equivariance. -/
def HasWeilPairing (ρ : GaloisRep ℚ (ZMod p) V) : Prop :=
  ∃ b : V →+ V →+ μ, (∀ x, b x x = 0) ∧ (∃ x y, b x y ≠ 0) ∧
    ∀ (g : Field.absoluteGaloisGroup ℚ) (x y : V),
      (((b (ρ g x) (ρ g y)).toMul : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ) =
        g (((b x y).toMul : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ)

private lemma separates {A : Type} [AddCommGroup A] [Module (ZMod p) A]
    {a : A} (ha : a ≠ 0) : ∃ l : A →+ ZMod p, l a ≠ 0 := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero (ZMod p) ha
  exact ⟨l.toAddMonoidHom, hl⟩

/-- Apply a linear functional on the p-th roots of unity to the Weil pairing.
Its value on a basis detects the determinant. -/
lemma det_of_pairing [Module.Finite (ZMod p) V] [Module.Free (ZMod p) V]
    (hdim : Module.rank (ZMod p) V = 2) (ρ : GaloisRep ℚ (ZMod p) V)
    (h : HasWeilPairing ρ) (g : Field.absoluteGaloisGroup ℚ) :
    ρ.det g = algebraMap ℤ_[p] (ZMod p) (cyclotomicCharacter (AlgebraicClosure ℚ) p g.toRingEquiv) := by
  have hμ : ∀ x : μ, p • x = 0 := by
    intro x
    apply Additive.toMul.injective
    apply Subtype.ext
    change (x.toMul.val) ^ p = 1
    exact x.toMul.property
  obtain ⟨B, halt, ⟨x, y, hxy⟩, heq⟩ := h
  letI : Module (ZMod p) μ := AddCommGroup.zmodModule hμ
  obtain ⟨l, hl⟩ := separates (p := p) hxy
  let e : V [⋀^Fin 2]→ₗ[ZMod p] ZMod p :=
    { toFun := fun v ↦ l (B (v 0) (v 1))
      map_update_add' := by
        intro _ v i a b
        fin_cases i <;> simp
      map_update_smul' := by
        intro _ v i r a
        fin_cases i <;> simp <;> rw [← ZMod.natCast_zmod_val r] <;>
          simp only [Nat.cast_smul_eq_nsmul, map_nsmul, AddMonoidHom.smul_apply, nsmul_eq_mul]
      map_eq_zero_of_eq' := by
        intro v i j hij hne
        have h01 : v 0 = v 1 := by
          fin_cases i <;> fin_cases j <;> first | contradiction | exact hij | exact hij.symm
        rw [h01, halt, map_zero] }
  have he : e ≠ 0 := by
    intro hz
    exact hl (DFunLike.congr_fun hz ![x, y])
  let χ : ZMod p := PadicInt.toZMod (cyclotomicCharacter (AlgebraicClosure ℚ) p g.toRingEquiv)
  have hact (a b : V) : B (ρ g a) (ρ g b) = χ.val • B a b := by
    let t : AlgebraicClosure ℚ := ((B a b).toMul : (AlgebraicClosure ℚ)ˣ)
    have ht : t ^ p ^ 1 = 1 := by
      rw [pow_one]
      have hu := congrArg Units.val
        (show ((B a b).toMul.val) ^ p = 1 from (B a b).toMul.property)
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using! hu
    have hg := cyclotomicCharacter.spec p (n := 1) g.toRingEquiv t ht
    rw [first_digit] at hg
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact (heq g a b).trans hg
  let b := Module.finBasisOfFinrankEq (ZMod p) V (n := 2)
    (Module.finrank_eq_of_rank_eq (by simpa using hdim))
  have hdet : e (ρ g ∘ b) = e b * ρ.det g := by
    calc
      _ = (e b • b.det) (ρ g ∘ b) := DFunLike.congr_fun (e.eq_smul_basis_det b) _
      _ = e b * LinearMap.det (ρ g) := by
        rw [AlternatingMap.smul_apply, b.det_comp, b.det_self, mul_one, smul_eq_mul]
      _ = _ := rfl
  apply mul_left_cancel₀ ((e.map_basis_ne_zero_iff b).mpr he)
  rw [← hdet]
  change l (B (ρ g (b 0)) (ρ g (b 1))) = l (B (b 0) (b 1)) * χ
  rw [hact, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

end Determinant

namespace Node

open WeierstrassCurve

/-- At the node in characteristic two, the inverse x-coordinate
on the torus is z + z⁻¹. This recurrence uses no smoothness hypothesis. -/
private lemma ladder {k : Type} [Field k] (E : WeierstrassCurve k)
    (h2 : (2 : k) = 0) (h₁ : E.a₁ = 1) (h₃ : E.a₃ = 0)
    (h₄ : E.a₄ = 0) (h₆ : E.a₆ = 0) (x z : k) (hz : z ≠ 0) (hx : x * (z + z⁻¹) = 1)
    (n : ℕ) : (E.Φ (n : ℤ)).eval x ≠ 0 ∧
      (E.ΨSq (n : ℤ)).eval x = (E.Φ (n : ℤ)).eval x * (z^n + (z⁻¹)^n) := by
  have h4 : (4 : k) = 0 := by rw [show (4 : k) = 2*2 by norm_num, h2, zero_mul]
  have hx0 := left_ne_zero_of_mul_eq_one hx
  induction n using Nat.twoStepInduction with
  | zero => simp [← one_add_one_eq_two] at h2; simp [h2]
  | one => simp [hx0, hx]
  | more m ih ih' =>
    have hp := congrArg (Polynomial.eval x) (kummerDivisionPolynomialRecurrence_nat E (m+1))
    have hs := congrArg (Polynomial.eval x) (kummerDivisionPolynomialMiddleRecurrence_nat E (m+1))
    have e₁ : ((m + 1 : ℕ) : ℤ) - 1 = m := by omega
    have e₂ : ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) := by omega
    simp only [eval_kummerBiquadraticPolynomial, eval_kummerBiquadraticMiddlePolynomial,
      eval_mul, eval_X, eval_one, eval_add, e₁, e₂, kummerBiquadraticHomogeneous,
      kummerBiquadraticMiddleHomogeneous, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, h2,h4,h₁,h₃,h₄,h₆, zero_mul,mul_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero, zero_add, one_pow, one_mul, sub_zero,
      mul_one] at hp hs
    have eq : (z ^ (m+1) + (z⁻¹) ^ (m+1)) * (z + z⁻¹) =
        z^m + (z⁻¹)^m + (z^(m+2)+(z⁻¹)^(m+2)) := by
      simp only [pow_succ]
      field_simp
      ring
    refine ⟨left_ne_zero_of_mul (hp ▸ mul_ne_zero (pow_ne_zero 2 ih'.1) (pow_ne_zero 2 hx0)), ?_⟩
    apply mul_right_cancel₀ ih.1
    rw [mul_right_comm _ (z ^ (m+2) + _), ← hp]
    rw [ih.2, ih'.2, ← mul_assoc _ _ (z^m+_), ← hp] at hs
    linear_combination -hs + ((E.Φ ((m+1 : ℕ) : ℤ)).eval x)^2 * x^2 * eq -
      ((E.Φ ((m+1 : ℕ) : ℤ)).eval x)^2 * x * (z^(m+1)+(z⁻¹)^(m+1)) * hx

section Reduction

variable {R L : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [Field L]
  [Algebra R L] [IsFractionRing R L] [IsIntegrallyClosed R] [IsAlgClosed L]

omit [IsDomain R] [IsLocalRing R] [IsAlgClosed L] in
private lemma integral_of_leading {f : R[X]} (hu : IsUnit f.leadingCoeff) {x : L}
    (hx : (f.map (algebraMap R L)).eval x = 0) :
    ∃ a : R, algebraMap R L a = x := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  have he : aeval x f = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
  have hm := (isIntegral_leadingCoeff_smul f x he).smul (↑hu.unit⁻¹ : R)
  rwa [smul_smul, show (↑hu.unit⁻¹ : R) * f.leadingCoeff = 1 from hu.unit.inv_mul, one_smul] at hm

include L in
private lemma lift_x (f : R[X]) (hu : IsUnit f.leadingCoeff) (x : ResidueField R)
    (hx : (f.map (residue R)).eval x = 0) : ∃ a : R, residue R a = x ∧ f.eval a = 0 := by
  classical
  have hr : f.map (residue R) ≠ 0 := fun h ↦ (residue_ne_zero_iff_isUnit _).mpr hu
    (by rw [← coeff_natDegree, ← coeff_map, h, coeff_zero])
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | h n ih =>
    have hpos : 0 < f.natDegree := by
      by_contra! h
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h), Polynomial.map_C, eval_C] at hx
      exact hr (by rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h), Polynomial.map_C,
        hx, C_0])
    obtain ⟨y,hy⟩ := (IsAlgClosed.splits (f.map (algebraMap R L))).exists_eval_eq_zero
      (degree_ne_of_natDegree_ne (by rw [natDegree_map_eq_of_injective
        (IsFractionRing.injective R L)]; exact hpos.ne'))
    obtain ⟨b,rfl⟩ := integral_of_leading hu hy
    have hb : f.IsRoot b := (IsFractionRing.injective R L) (by rw [← eval_map_apply,hy,map_zero])
    obtain ⟨g,rfl⟩ := dvd_iff_isRoot.mpr hb
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      eval_mul, eval_sub, eval_X, eval_C] at hx
    rcases mul_eq_zero.mp hx with he | he
    · exact ⟨b,(sub_eq_zero.mp he).symm,hb⟩
    have hg : IsUnit g.leadingCoeff := by
      simpa only [leadingCoeff_mul, (monic_X_sub_C b).leadingCoeff, one_mul] using hu
    have hl : g.natDegree < n := by
      rw [← hn, natDegree_mul (X_sub_C_ne_zero _) (leadingCoeff_ne_zero.mp hg.ne_zero),
        natDegree_X_sub_C]
      omega
    obtain ⟨a,ha,he'⟩ := ih _ hl g hg he (fun h ↦ (residue_ne_zero_iff_isUnit _).mpr hg
      (by rw [← coeff_natDegree, ← coeff_map, h, coeff_zero])) rfl
    exact ⟨a,ha,by rw [eval_mul,he',mul_zero]⟩

end Reduction

section Doubling

variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]

omit [IsDomain R] in
private lemma contract (E : WeierstrassCurve R)
    (h2 : residue R 2 = 0) (h₁ : E.a₁ = 1) (h₃ : E.a₃ = 0)
    (h₄ : residue R E.a₄ = 0) (h₆ : E.a₆ = 0)
    (a b : R) (ha : IsUnit a) (he : residue R a = residue R b) :
    let f := E.Φ 2
    let g := E.ΨSq 2
    IsUnit (g.eval a) ∧ IsUnit (f.eval a) ∧
      ∃ c : R, residue R c = 0 ∧ f.eval a * g.eval b - f.eval b * g.eval a = (a-b) * c := by
  let f := E.Φ 2
  let g := E.ΨSq 2
  have h4 : residue R 4 = 0 := by
    rw [show (4 : R) = 2*2 by norm_num,map_mul,h2,zero_mul]
  have hf (x : R) : f.eval x = x^4-E.b₄*x^2-2*E.b₆*x-E.b₈ := by simp [f,Φ_two]
  have hg (x : R) : g.eval x = 4*x^3+E.b₂*x^2+2*E.b₄*x+E.b₆ := by simp [g,ΨSq_two,Ψ₂Sq]
  have hna := (residue_ne_zero_iff_isUnit _).mpr ha
  have h' : (2 : ResidueField R) = 0 := (map_ofNat (residue R) 2).symm.trans h2
  have h'' : (4 : ResidueField R) = 0 := (map_ofNat (residue R) 4).symm.trans h4
  change IsUnit (g.eval a) ∧ IsUnit (f.eval a) ∧ _
  let u := (a+b)*(a^2+b^2-E.b₄)-2*E.b₆
  let v := 4*(a^2+a*b+b^2)+E.b₂*(a+b)+2*E.b₄
  have hab : residue R (a+b) = 0 := by rw [map_add,he,← two_mul,h',zero_mul]
  refine ⟨(residue_ne_zero_iff_isUnit _).mp ?_, (residue_ne_zero_iff_isUnit _).mp ?_,
    u*g.eval b - v*f.eval b, ?_, ?_⟩
  · simp [hg,WeierstrassCurve.b₂, WeierstrassCurve.b₆,h₁,h₃,h₆,map_ofNat,h',h'',hna]
  · simp [hf,WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,h₁,h₃,h₄,h₆,
      map_ofNat,h',hna]
  · have hu : residue R u = 0 := by unfold u; rw [map_sub, map_mul,hab, map_mul,h2]; ring
    have hv : residue R v = 0 := by
      unfold v
      rw [map_add,map_add,map_mul,h4,map_mul,hab,map_mul,h2]
      ring
    rw [map_sub,map_mul,hu,map_mul,hv]; ring
  · change f.eval a * g.eval b - f.eval b * g.eval a = _
    have hu : f.eval a - f.eval b = (a-b)*u := by rw [hf,hf]; unfold u; ring
    have hv : g.eval a - g.eval b = (a-b)*v := by rw [hg,hg]; unfold v; ring
    linear_combination g.eval b * hu - f.eval b * hv

variable {L : Type} [Field L] [Algebra R L] [IsFractionRing R L] [DecidableEq L]

/-- Iterating duplication multiplies the x-gap by a nonunit at every step.
After a full period on odd torsion, this forces the original x-gap to vanish. -/
private lemma unique_x (E : WeierstrassCurve R)
    (F : WeierstrassCurve L) [F.IsElliptic] (hF : F = E.map (algebraMap R L))
    (h2 : residue R 2 = 0) (h₁ : E.a₁ = 1) (h₃ : E.a₃ = 0)
    (h₄ : residue R E.a₄ = 0) (h₆ : E.a₆ = 0)
    (P Q : F.toAffine.Point) (a b : R)
    (ha : IsUnit a) (he : residue R a = residue R b)
    (hx : P.xRep = ![algebraMap R L a,1]) (hy : Q.xRep = ![algebraMap R L b,1])
    {n : ℕ} (hn : 0 < n) (hp : 2^n • P = P) (hq : 2^n • Q = Q) : a = b := by
  let f := E.Φ 2
  let g := E.ΨSq 2
  let φ := algebraMap R L
  have dbl (T : F.toAffine.Point) (x : R) (ht : T.xRep = ![φ x,1]) (hu : IsUnit (g.eval x)) :
      (2 • T).xRep = ![φ (f.eval x * (↑hu.unit⁻¹ : R)),1] := by
    rcases T with _ | ⟨u,v,h⟩
    · exact False.elim (zero_ne_one (α := L) (congrFun ht 1))
    have eu : u = φ x := congrFun ht 0
    subst u
    have hh := divisionPolynomialXHomogeneous_nat F 2 h
    rw [natCast_zsmul, Nat.cast_ofNat] at hh
    have hΨ : F.ΨSq 2 = g.map φ := by rw [hF, map_ΨSq]
    have hΦ : F.Φ 2 = f.map φ := by rw [hF, map_Φ]
    rw [hΨ,hΦ,eval_map_apply,eval_map_apply] at hh
    have hne := (hu.map φ).ne_zero
    change ((2 : ℕ) • Affine.Point.some (φ x) v h).xRep 0 * φ (g.eval x) =
      ((2 : ℕ) • Affine.Point.some (φ x) v h).xRep 1 * φ (f.eval x) at hh
    generalize (2 : ℕ) • Affine.Point.some (φ x) v h = T at hh ⊢
    rcases T with _ | ⟨u',v',h'⟩
    · simp [Affine.Point.xRep,hne] at hh
    · have e : u' * φ (g.eval x) = φ (f.eval x) := by simpa [Affine.Point.xRep] using hh
      have e' : φ (f.eval x * (↑hu.unit⁻¹ : R)) = u' := by
        rw [map_mul, ← e, mul_assoc, ← map_mul, show g.eval x * (↑hu.unit⁻¹ : R) = 1
          from hu.unit.mul_inv, map_one, mul_one]
      rw [e']; rfl
  have it (k : ℕ) : ∃ x y c : R, IsUnit x ∧ residue R x = residue R y ∧
      (2^k • P).xRep = ![φ x,1] ∧ (2^k • Q).xRep = ![φ y,1] ∧
      x-y = (a-b)*c ∧ (0 < k → residue R c = 0) := by
    induction k with
    | zero => exact ⟨a,b,1,ha,he,by simpa using hx, by simpa using hy, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨x,y,c,hu,hr,hP,hQ,hc,_⟩ := ih
      obtain ⟨ug,uf,d,hd,hxy⟩ := contract E h2 h₁ h₃ h₄ h₆ x y hu hr
      have uy : IsUnit y := (residue_ne_zero_iff_isUnit _).mp
        (hr ▸ (residue_ne_zero_iff_isUnit _).mpr hu)
      have vg : IsUnit (g.eval y) := (contract E h2 h₁ h₃ h₄ h₆ y y uy rfl).1
      let i : R := ↑ug.unit⁻¹
      let j : R := ↑vg.unit⁻¹
      have hi : g.eval x * i = 1 := ug.unit.mul_inv
      have hj : g.eval y * j = 1 := vg.unit.mul_inv
      have hh : f.eval x * i - f.eval y * j = (a-b)*(c*d*i*j) := by
        rw [show (a-b)*(c*d*i*j) = (x-y)*d*i*j by rw [hc]; ring, ← hxy]
        linear_combination f.eval y * j * hi - f.eval x * i * hj
      have hz : residue R (c*d*i*j) = 0 := by rw [map_mul,map_mul,map_mul,hd]; ring
      rw [pow_succ',mul_smul,mul_smul]
      refine ⟨_,_,_,uf.mul (Units.isUnit _),?_,dbl _ _ hP ug,dbl _ _ hQ vg,hh,fun _ ↦ hz⟩
      exact sub_eq_zero.mp (by rw [← map_sub,hh,map_mul,hz,mul_zero])
  obtain ⟨x,y,c,_,_,hP,hQ,hc,hz⟩ := it n
  rw [hp,hx] at hP
  rw [hq,hy] at hQ
  have e : a = x := (IsFractionRing.injective R L) (congrFun hP 0)
  have e' : b = y := (IsFractionRing.injective R L) (congrFun hQ 0)
  rw [← e,← e'] at hc
  by_contra h
  have ec : c = 1 := mul_left_cancel₀ (sub_ne_zero.mpr h) (hc.symm.trans (mul_one _).symm)
  simpa [ec] using hz hn

end Doubling

section Torus

variable {R L : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field L] [Algebra R L] [IsFractionRing R L] [IsIntegrallyClosed R] [IsAlgClosed L]
    [DecidableEq L] (W : WeierstrassCurve R) (F : WeierstrassCurve L) [F.IsElliptic]
    (hF : F = W.map (algebraMap R L))
    (h2 : residue R 2 = 0) (h₁ : W.a₁ = 1) (h₃ : W.a₃ = 0)
    (h₄ : residue R W.a₄ = 0) (h₆ : W.a₆ = 0)

include h2 h₁ h₃ h₄ h₆ in
omit [IsDomain R] [IsIntegrallyClosed R] in
private lemma reduced (x : R) (z : ResidueField R) (hz : z ≠ 0)
    (hx : residue R x * (z + z⁻¹) = 1) (n : ℕ) :
    IsUnit ((W.Φ n).eval x) ∧
      residue R ((W.ΨSq n).eval x) = residue R ((W.Φ n).eval x) * (z^n + (z⁻¹)^n) := by
  rw [← residue_ne_zero_iff_isUnit, ← eval_map_apply, ← eval_map_apply,
    ← WeierstrassCurve.map_Φ, ← WeierstrassCurve.map_ΨSq]
  exact ladder _ ((map_ofNat _ 2).symm.trans h2)
    (by simp [h₁]) (by simp [h₃]) (by simpa using h₄) (by simp [h₆]) _ _ hz hx n

include hF h2 h₁ h₃ h₄ h₆ in
omit [IsDomain R] [IsFractionRing R L] [IsIntegrallyClosed R] [IsAlgClosed L] in
private lemma multiple (x : R) (z : ResidueField R) (hz : z ≠ 0)
    (hx : residue R x * (z + z⁻¹) = 1)
    {y : L} (h : F.toAffine.Nonsingular (algebraMap R L x) y)
    (n : ℕ) (b : R) (hb : residue R b * (z^n + (z⁻¹)^n) = 1) :
    ∃ c : R, residue R c = residue R b ∧
      (n • Affine.Point.some _ _ h).xRep = ![algebraMap R L c,1] := by
  let f := (W.Φ n).eval x
  let u := (W.ΨSq n).eval x
  obtain ⟨hf,hu⟩ := reduced W h2 h₁ h₃ h₄ h₆ x z hz hx n
  have he : residue R b * residue R u = residue R f := by
    unfold u f
    rw [hu, mul_left_comm, hb, mul_one]
  have ht : IsUnit u := (residue_ne_zero_iff_isUnit _).mp (right_ne_zero_of_mul
    (he.symm ▸ (residue_ne_zero_iff_isUnit _).mpr hf))
  let c : R := f * (↑ht.unit⁻¹ : R)
  have hc : c * u = f := by unfold c; rw [mul_assoc,show (↑ht.unit⁻¹ : R)*u = 1 from ht.unit.inv_mul,mul_one]
  refine ⟨c,mul_right_cancel₀ ((residue_ne_zero_iff_isUnit _).mpr ht) (by rw [← map_mul,hc,he]),?_⟩
  have hh := divisionPolynomialXHomogeneous_nat F n h
  rw [natCast_zsmul, show F.Φ n = (W.Φ n).map (algebraMap R L) from by rw [hF,map_Φ],
    show F.ΨSq n = (W.ΨSq n).map (algebraMap R L) from by rw [hF,map_ΨSq],
    eval_map_apply, eval_map_apply] at hh
  let φ := algebraMap R L
  change (n • Affine.Point.some _ _ h).xRep 0 * φ u =
    (n • Affine.Point.some _ _ h).xRep 1 * φ f at hh
  have hne := (ht.map φ).ne_zero
  generalize n • Affine.Point.some _ _ h = T at hh ⊢
  rcases T with _ | ⟨a,b,k⟩
  · simp [Affine.Point.xRep,hne] at hh
  · have e : a * φ u = φ f := by simpa [Affine.Point.xRep] using hh
    have eq : a = φ c := mul_right_cancel₀ hne (by rw [e,← map_mul,hc])
    rw [Affine.Point.xRep_some,eq]

include hF h2 h₁ h₃ h₄ h₆ in
omit [DecidableEq L] in
private lemma torus_lift {p : ℕ} (hp : IsUnit (p : R)) (ho : Odd p)
    (z : ResidueField R) (hz : z ≠ 0) (h1 : z ≠ 1) (hzp : z^p = 1) :
    ∃ (a b : R) (_ : F.toAffine.Nonsingular (algebraMap R L a) (algebraMap R L b)),
      residue R a * (z + z⁻¹) = 1 ∧ (F.ΨSq p).eval (algebraMap R L a) = 0 := by
  have e2 : (2 : ResidueField R) = 0 := (map_ofNat _ 2).symm.trans h2
  have hne : z + z⁻¹ ≠ 0 := by
    intro h
    apply h1
    apply sub_eq_zero.mp
    apply (pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp
    have he := congrArg (z * ·) h
    rw [mul_add,mul_inv_cancel₀ hz,mul_zero] at he
    rw [sub_sq, e2,zero_mul,zero_mul,sub_zero,one_pow,sq,he]
  obtain ⟨x,hx⟩ := residue_surjective (z + z⁻¹)⁻¹
  have ex : residue R x * (z + z⁻¹) = 1 := hx.symm ▸ inv_mul_cancel₀ hne
  have hu : IsUnit (W.preΨ' p).leadingCoeff := by
    rw [W.leadingCoeff_preΨ' hp.ne_zero, if_neg (Nat.not_even_iff_odd.mpr ho)]
    exact hp
  have hh := (reduced W h2 h₁ h₃ h₄ h₆ x z hz ex p).2
  rw [inv_pow,hzp,inv_one,one_add_one_eq_two,e2,mul_zero, W.ΨSq_ofNat,
    if_neg (Nat.not_even_iff_odd.mpr ho), mul_one, eval_pow, map_pow,
    pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0), ← eval_map_apply] at hh
  obtain ⟨a,ha,he⟩ := lift_x (L := L) _ hu _ hh
  obtain ⟨b,hb⟩ := (IsAlgClosed.splits (fiberPolynomial F (algebraMap R L a))).exists_eval_eq_zero
    (by apply degree_ne_of_natDegree_ne; unfold fiberPolynomial; rw [(isMonicOfDegree_add_add_two _ _).natDegree_eq]; decide)
  have hb' : (yPoly W a |>.map (algebraMap R L)).eval b = 0 := by
    rw [map_yPoly, ← hF]; exact hb
  obtain ⟨c,rfl⟩ := integral_of_leading (f := yPoly W a)
    (by unfold yPoly; rw [(isMonicOfDegree_add_add_two _ _).monic.leadingCoeff]; exact isUnit_one) hb'
  refine ⟨a,c,Affine.equation_iff_nonsingular.mp
    ((equation_iff_eval_fiberPolynomial _ _ _).mpr hb), by rw [ha,ex], ?_⟩
  rw [hF, map_ΨSq,eval_map_apply,W.ΨSq_ofNat,eval_mul,eval_pow,he,zero_pow (by decide),
    zero_mul,map_zero]

end Torus

section AtTwo

local notation "Ω" => AlgebraicClosure ℚ_[2]
local notation "Γ" => Field.absoluteGaloisGroup ℚ_[2]
local notation "I" => AddSubgroup.inertia
  (Submodule.toAddSubgroup (IsLocalRing.maximalIdeal Z2bar) : AddSubgroup Z2bar) Γ
local notation "ρ" => residue Z2bar
local notation "ι" => algebraMap Z2bar Ω

private lemma two_zero : ρ 2 = 0 := by
  rw [residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  apply NNReal.coe_lt_coe.mp
  change spectralNorm ℚ_[2] Ω (ι 2) < 1
  rw [map_ofNat, ← map_ofNat (algebraMap ℚ_[2] Ω) 2,spectralNorm_extends]
  exact_mod_cast Padic.norm_p_lt_one (p := 2)

private lemma odd_unit {p : ℕ} (ho : Odd p) : IsUnit (p : Z2bar) := by
  obtain ⟨m,rfl⟩ := ho
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one, map_add, map_mul,
    two_zero, zero_mul, zero_add, map_one]
  exact one_ne_zero

private noncomputable def onRing (g : Γ) : Z2bar ≃+* Z2bar where
  toFun := fun x ↦ g • x
  invFun := fun x ↦ g⁻¹ • x
  left_inv := inv_smul_smul g
  right_inv := smul_inv_smul g
  map_mul' x y := Subtype.ext (map_mul g x.val y.val)
  map_add' x y := Subtype.ext (map_add g x.val y.val)

private lemma inertia_fix {g : Γ} (h : g ∈ I) (a : Z2bar) : ρ (onRing g a) = ρ a := by
  apply sub_eq_zero.mp
  rw [← map_sub, residue_eq_zero_iff]
  exact AddSubgroup.mem_inertia.mp h a

private lemma get_z {p : ℕ} [hp : Fact p.Prime] (ho : Odd p) :
    ∃ z : Z2bar, ρ z ≠ 0 ∧ ρ z ≠ 1 ∧ (ρ z)^p = 1 ∧
      ∀ g : Γ, onRing g z = z ^ (PadicInt.toZMod (p := p) (cyclotomicCharacter (AlgebraicClosure ℚ) p
        (Field.absoluteGaloisGroup.map (algebraMap ℚ ℚ_[2]) g).toRingEquiv)).val := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) p
  let i := AlgebraicClosure.map (algebraMap ℚ ℚ_[2])
  have h : i ζ ^ p = 1 := by rw [← map_pow,hζ.pow_eq_one,map_one]
  have hi : _root_.IsIntegral Z2bar (i ζ) :=
    _root_.IsIntegral.of_pow hp.out.pos (by rw [h]; exact isIntegral_one)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hpz : z ^ p = 1 := (IsFractionRing.injective Z2bar Ω) (by rw [map_pow,hz,h,map_one])
  have hr : (ρ z)^p = 1 := by rw [← map_pow,hpz,map_one]
  refine ⟨z,fun e ↦ by simp [e,hp.out.ne_zero] at hr, ?_, hr, fun g ↦ ?_⟩
  · intro h1
    have e := eq_one_of_pow_eq_one_of_residue_eq_one (odd_unit ho) hpz h1
    exact hζ.ne_one hp.out.one_lt (i.injective (by rw [← hz,e,map_one,map_one]))
  · let σ := Field.absoluteGaloisGroup.map (algebraMap ℚ ℚ_[2]) g
    have hg := cyclotomicCharacter.spec p (n := 1) σ.toRingEquiv ζ (by rw [pow_one,hζ.pow_eq_one])
    rw [first_digit] at hg
    apply (IsFractionRing.injective Z2bar Ω)
    change g (ι z) = _
    rw [map_pow,hz,← Field.absoluteGaloisGroup.lift_map (algebraMap ℚ ℚ_[2]) g ζ]
    exact (congrArg i hg).trans (map_pow i ζ _)

private lemma fourth : ρ (P.freyCurveInt.a₄ : Z2bar) = 0 := by
  have hb : 2 ∣ P.b := (ZMod.intCast_zmod_eq_zero_iff_dvd P.b 2).mp P.hb2
  have hd : (32 : ℤ) ∣ -(P.a ^ P.p) * P.b ^ P.p :=
    dvd_mul_of_dvd_right (show (2:ℤ)^5 ∣ P.b ^ P.p from
      (pow_dvd_pow_of_dvd hb 5).trans (pow_dvd_pow _ P.hp5)) _
  obtain ⟨j,hj⟩ := hd
  have h : P.freyCurveInt.a₄ = 2*j := by
    change -(P.a ^ P.p) * P.b ^ P.p / 16 = _
    rw [hj,show 32*j = (2*j)*16 by ring,Int.mul_ediv_cancel _ (by decide)]
  rw [h,Int.cast_mul,Int.cast_ofNat,map_mul,two_zero,zero_mul]

private lemma periodic {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] (x : V) :
    (2:ℕ)^(p-1) • x = x := by
  have h : (2 : ZMod p) ≠ 0 := by
    intro e
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e)))
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), Nat.cast_pow, Nat.cast_two,
    ZMod.pow_card_sub_one_eq_one h, one_smul]

noncomputable def chi (p : ℕ) [Fact p.Prime] (g : Γ) : ZMod p :=
  PadicInt.toZMod (p := p) (cyclotomicCharacter (AlgebraicClosure ℚ) p
    (Field.absoluteGaloisGroup.map (algebraMap ℚ ℚ_[2]) g).toRingEquiv)

open scoped Classical

set_option maxHeartbeats 1000000 in
/-- Construction of a cyclotomic line up to an unramified sign at two.
The p-division polynomial lifts a torus coordinate. Comparing all multiples
and applying uniqueness of x leaves only the ambiguity P versus -P. -/
lemma toric_line :
    haveI : Fact P.p.Prime := ⟨P.pp⟩
    let E := P.freyCurve.map (algebraMap ℚ ℚ_[2])
    ∃ x : E.AbsoluteTorsion P.p, x ≠ 0 ∧ ∀ g : Γ,
      ∃ s : ℤ, s*s = 1 ∧ (g ∈ I → s = 1) ∧
        E.galoisRep P.p P.hppos g x = (s * chi P.p g) • x := by
  letI : Fact P.p.Prime := ⟨P.pp⟩
  let E := P.freyCurve.map (algebraMap ℚ ℚ_[2])
  let F := E.map (algebraMap ℚ_[2] Ω)
  let W := P.freyCurveInt.map (Int.castRingHom Z2bar)
  have hF : F = W.map ι := by
    unfold F E W
    rw [← FreyCurve.map P, WeierstrassCurve.map_map, WeierstrassCurve.map_map,
      WeierstrassCurve.map_map]
    exact congrArg P.freyCurveInt.map (RingHom.ext_int _ _)
  have h₁ : W.a₁ = 1 := map_one _
  have h₃ : W.a₃ = 0 := map_zero _
  have h₄ : ρ W.a₄ = 0 := fourth P
  have h₆ : W.a₆ = 0 := map_zero _
  obtain ⟨z,hz,h1,hp,hg⟩ := get_z P.hp_odd
  obtain ⟨a,b,h,ha,he⟩ := torus_lift W F hF two_zero h₁ h₃ h₄ h₆ (odd_unit P.hp_odd)
    P.hp_odd _ hz h1 hp
  let x : E.AbsoluteTorsion P.p := ⟨Affine.Point.some _ _ h,
    (Submodule.mem_torsionBy_iff _ _).mpr ((psiSq_eval_eq_zero_iff_nsmul_eq_zero F h).mp he)⟩
  let τ := E.galoisRep P.p P.hppos
  have hn : x ≠ 0 := fun e ↦ Affine.Point.some_ne_zero h (congrArg Subtype.val e)
  refine ⟨x, hn, fun g ↦ ?_⟩
  let n := (chi P.p g).val
  let d := onRing g a
  have hd : ρ d * ((ρ z)^n + (ρ z)⁻¹^n) = 1 := by
    let f := ResidueField.mapEquiv (onRing g)
    have hm (v : Z2bar) : f (ρ v) = ρ (onRing g v) := rfl
    have e := congrArg f ha
    rw [map_mul,map_add,map_inv₀,hm,hm,hg,map_pow, map_one] at e
    rw [inv_pow]
    exact e
  obtain ⟨c,hc,ht⟩ := multiple W F hF two_zero h₁ h₃ h₄ h₆ a _ hz ha h n d hd
  have hu := (residue_ne_zero_iff_isUnit _).mp (left_ne_zero_of_mul_eq_one hd)
  have hp2 : P.p ≠ 2 := by have := P.hp5; omega
  have hper (y : E.AbsoluteTorsion P.p) : (2:ℕ)^(P.p-1) • y.val = y.val :=
    congrArg Subtype.val (periodic hp2 y)
  have heq : d = c := unique_x W F hF two_zero h₁ h₃ h₄ h₆ (τ g x).val (n • x).val d c
    hu hc.symm rfl ht (show 0 < P.p-1 by have := P.hp5; omega) (hper _) (hper _)
  have e : (τ g x).val.xRep = (n • x).val.xRep := by
    change ![ι d,1] = (n • Affine.Point.some _ _ h).xRep
    rw [ht,heq]
  have e' : n • x = chi P.p g • x := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod P.p)]
    simp [n]
  rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep e with hplus | hminus
  · refine ⟨1,rfl,fun _ ↦ rfl,?_⟩
    rw [Int.cast_one,one_mul,← e']
    exact Subtype.ext hplus
  · refine ⟨-1,by decide,?_,?_⟩
    · intro hi
      have hz' : (ρ z)^n = (ρ z)^1 := by
        rw [pow_one]; exact (map_pow ρ z n).symm.trans ((congrArg ρ (hg g).symm).trans (inertia_fix hi z))
      have hpr := isPrimitiveRoot_of_mem_nthRootsFinset P.pp
        ((mem_nthRootsFinset P.hppos _).mpr hp) h1
      have hn1 : n = 1 := hpr.pow_inj (chi P.p g).val_lt P.pp.one_lt hz'
      rw [hn1,one_smul] at hminus
      change Affine.Point.some (ι d) (ι (onRing g b)) _ = -Affine.Point.some _ _ h at hminus
      rw [Affine.Point.neg_some, Affine.Point.some.injEq] at hminus
      have hf1 : F.a₁ = 1 := by rw [hF,map_a₁,h₁,map_one]
      have hf3 : F.a₃ = 0 := by rw [hF,map_a₃,h₃,map_zero]
      have ey : onRing g b = -b - a := by
        apply (IsFractionRing.injective Z2bar Ω)
        rw [map_sub,map_neg,hminus.2,Affine.negY]
        change -ι b - F.a₁ * ι a - F.a₃ = _
        rw [hf1,hf3,one_mul,sub_zero]
      have eb := inertia_fix hi b
      rw [ey,map_sub,map_neg] at eb
      have htwo : (2 : ResidueField Z2bar) = 0 := (map_ofNat _ 2).symm.trans two_zero
      exfalso
      apply left_ne_zero_of_mul_eq_one ha
      linear_combination -eb - (ρ b) * htwo
    · rw [Int.cast_neg,Int.cast_one,neg_one_mul,neg_smul,← e']
      exact Subtype.ext hminus

end AtTwo
end Node

section Complement

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    [Module.Finite (ZMod p) V] [Module.Free (ZMod p) V]

/-- In dimension two an eigenline of character sign times determinant
gives a quotient of character sign. -/
private lemma complement (hdim : Module.rank (ZMod p) V = 2) (x : V) (hx : x ≠ 0) :
    ∃ π : V →ₗ[ZMod p] ZMod p, Function.Surjective π ∧
      ∀ (f : Module.End (ZMod p) V) (s : ℤ), s*s = 1 → LinearMap.det f ≠ 0 →
        f x = (s * LinearMap.det f) • x → ∀ y, π (f y) = s * π y := by
  let b := Module.finBasisOfFinrankEq (ZMod p) V (n := 2)
    (Module.finrank_eq_of_rank_eq (by simpa using hdim))
  let π : V →ₗ[ZMod p] ZMod p :=
    { toFun := fun y ↦ b.repr x 0 * b.repr y 1 - b.repr x 1 * b.repr y 0
      map_add' := by intro y z; simp; ring
      map_smul' := by intro c y; simp; ring }
  have hπ (y : V) : π y = b.det ![x,y] := by
    simp [π, Module.Basis.det_apply,Matrix.det_fin_two,Module.Basis.toMatrix_apply,mul_comm]
  refine ⟨π, LinearMap.surjective_iff_ne_zero.mpr ?_, fun f s hs hd hf y ↦ ?_⟩
  · intro h
    apply hx
    apply b.repr.injective
    ext i
    have h0 := DFunLike.congr_fun h (b 1)
    have h1 := DFunLike.congr_fun h (b 0)
    simp [π] at h0 h1
    fin_cases i <;> simp_all
  · have h := b.det_comp f ![x,y]
    rw [show (⇑f ∘ ![x,y]) = ![(s * LinearMap.det f) • x,f y] by
        funext i; fin_cases i <;> simp [hf], ← hπ] at h
    have h' : (s : ZMod p) * LinearMap.det f * π (f y) = LinearMap.det f * π y := by
      refine Eq.trans ?_ h
      simp [π, Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply]
      ring
    have hs' : (s : ZMod p) * s = 1 := by rw [← Int.cast_mul,hs,Int.cast_one]
    apply mul_left_cancel₀ hd
    calc
      _ = (s : ZMod p) * (s * LinearMap.det f * π (f y)) := by rw [← mul_assoc, ← mul_assoc,hs',one_mul]
      _ = _ := by rw [h']; ring

end Complement

namespace Theta

open WeierstrassCurve Affine Affine.CoordinateRing Filter
open scoped Polynomial.Bivariate Classical
noncomputable section

variable {k : Type} [Field k] {W : Affine k}

/-- Pole order at infinity for a nonzero affine function. The norm formula
gives weights 2 for X and 3 for Y, with opposite parities in the two summands. -/
private abbrev wt (u : W.CoordinateRing) := (Algebra.norm k[X] u).natDegree
private abbrev X₀ (W : Affine k) := mk W (C X)
private abbrev Y₀ (W : Affine k) := mk W Y
private abbrev c (W : Affine k) (a : k) := algebraMap k W.CoordinateRing a

private lemma parts (f g : k[X]) (n : ℕ) :
    wt (f • (1 : W.CoordinateRing) + g • Y₀ W) ≤ n ↔
      2 * f.natDegree ≤ n ∧ (g = 0 ∨ 2 * g.natDegree + 3 ≤ n) := by
  rw [wt, natDegree_le_iff_degree_le, degree_norm_smul_basis, max_le_iff]
  by_cases hf : f = 0 <;> by_cases hg : g = 0 <;>
    simp [hf, hg, degree_eq_natDegree, two_mul] <;> norm_cast

private lemma wt_add (u v : W.CoordinateRing) (n : ℕ) (h : wt u ≤ n) (j : wt v ≤ n) :
    wt (u+v) ≤ n := by
  obtain ⟨f,g,rfl⟩ := exists_smul_basis_eq u
  obtain ⟨a,b,rfl⟩ := exists_smul_basis_eq v
  rw [add_add_add_comm, ← add_smul, ← add_smul]
  rw [parts] at h j ⊢
  constructor
  · have := natDegree_add_le f a
    omega
  · rcases h.2 with rfl | hg
    · simpa using j.2
    rcases j.2 with rfl | hb
    · simp [hg]
    right
    have := natDegree_add_le g b
    omega

private lemma wt_mul {u v : W.CoordinateRing} (hu : u ≠ 0) (hv : v ≠ 0) :
    wt (u*v) = wt u + wt v := by
  rw [wt,map_mul,natDegree_mul (mt Algebra.norm_eq_zero_iff.mp hu) (mt Algebra.norm_eq_zero_iff.mp hv)]

private lemma wt_prod (u v : W.CoordinateRing) : wt (u*v) ≤ wt u + wt v := by
  by_cases hu : u = 0
  · simp [hu,wt]
  by_cases hv : v = 0
  · simp [hv,wt]
  exact (wt_mul hu hv).le

private lemma wt_pow (u : W.CoordinateRing) (n : ℕ) : wt (u^n) = n * wt u := by
  rw [wt, map_pow, natDegree_pow]

private lemma wt_poly (W : Affine k) (f : k[X]) : wt (mk W (C f)) = 2 * f.natDegree := by
  change (Algebra.norm k[X] (algebraMap k[X] W.CoordinateRing f)).natDegree = _
  rw [Algebra.norm_algebraMap, Module.finrank_eq_card_basis (CoordinateRing.basis W),
    Fintype.card_fin, natDegree_pow]

private lemma wt_c (W : Affine k) (a : k) : wt (c W a) = 0 := by
  change wt (mk W (C (C a))) = _
  rw [wt_poly, natDegree_C, mul_zero]

private lemma wt_smul (a : k) (u : W.CoordinateRing) : wt (a • u) ≤ wt u := by
  rw [Algebra.smul_def]
  exact (wt_prod _ _).trans (by rw [wt_c,zero_add])

private lemma wt_x (W : Affine k) (a : k) : wt (XClass W a) = 2 := by
  rw [XClass,wt_poly,natDegree_X_sub_C,mul_one]

private def space (W : Affine k) (n : ℕ) : Submodule k W.CoordinateRing where
  carrier := {u | wt u ≤ n}
  zero_mem' := by simp [wt]
  add_mem' := fun h j ↦ wt_add _ _ n h j
  smul_mem' a u h := (wt_smul a u).trans h

private lemma wt_const (u : W.CoordinateRing) (h : wt u = 0) : ∃ a, u = c W a := by
  obtain ⟨f,g,rfl⟩ := exists_smul_basis_eq u
  obtain ⟨hf,hg⟩ := (parts _ _ 0).mp h.le
  have H : g = 0 := hg.resolve_right (by omega)
  refine ⟨f.coeff 0, ?_⟩
  rw [H,zero_smul,add_zero,CoordinateRing.smul,mul_one]
  change _ = mk W (C (C (f.coeff 0)))
  rw [eq_C_of_natDegree_eq_zero (show f.natDegree = 0 by omega) |>.symm]
private def ev {a b : k} (h : W.Nonsingular a b) : W.CoordinateRing →+* k :=
  AdjoinRoot.lift (evalRingHom a) b (by
    rw [← eval_map]
    simpa [polynomial, sub_eq_zero, add_mul, add_assoc] using (equation_iff a b).mp h.left)

private def atP (P : W.Point) (f : W.CoordinateRing) : k :=
  match P with
  | .zero => 0
  | .some _ _ h => ev h f

private lemma ev_form {a b : k} (h : W.Nonsingular a b) (f g : k[X]) :
    ev h (f • (1 : W.CoordinateRing) + g • Y₀ W) = f.eval a + g.eval a * b := by
  simp [CoordinateRing.smul,Y₀,ev,CoordinateRing.mk]

private lemma ev_c {a b : k} (h : W.Nonsingular a b) (t : k) : ev h (c W t) = t := by
  change ev h (mk W (C (C t))) = _
  simp [ev,CoordinateRing.mk]

private lemma ev_norm {a b : k} (h : W.Nonsingular a b) (u : W.CoordinateRing) :
    (Algebra.norm k[X] u).eval a = ev h u * ev ((nonsingular_neg ..).mpr h) u := by
  obtain ⟨f,g,rfl⟩ := exists_smul_basis_eq u
  rw [norm_smul_basis,ev_form,ev_form]
  simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X,negY]
  linear_combination (g.eval a)^2 * (equation_iff a b).mp h.left

variable [IsAlgClosed k] [W.IsElliptic]

private lemma fibre (W : Affine k) [W.IsElliptic] (a : k) : ∃ b, W.Nonsingular a b := by
  obtain ⟨b,h⟩ := IsAlgClosed.exists_root (yPoly W a) (by
    have ht : (yPoly W a).natDegree = 2 := by unfold yPoly; compute_degree!
    intro e
    have : (yPoly W a).natDegree = 0 := natDegree_eq_of_degree_eq_some e
    omega)
  refine ⟨b,equation_iff_nonsingular.mp ((equation_iff' _ _).mpr ?_)⟩
  simp [IsRoot,yPoly] at h
  linear_combination h

variable [Infinite k]

private lemma pt_inf (W : Affine k) [W.IsElliptic] : Infinite W.Point := by
  choose y h using fibre W
  exact Infinite.of_injective (fun x ↦ Affine.Point.some x (y x) (h x))
    (fun x z e ↦ (Affine.Point.some.inj e).1)

omit [Infinite k] in
private lemma zeros (u : W.CoordinateRing) (hu : u ≠ 0) :
    ∃ S : Finset W.Point, S.card ≤ 2 * wt u + 1 ∧ ∀ Q, atP Q u = 0 → Q ∈ S := by
  let R := (Algebra.norm k[X] u).roots.toFinset
  choose y h using fibre W
  let F (a : k) := Affine.Point.some a (y a) (h a)
  refine ⟨insert 0 (R.image F ∪ R.image (fun t ↦ -F t)), ?_, ?_⟩
  · have hr : R.card ≤ wt u := (Multiset.toFinset_card_le _).trans (card_roots' _)
    have h1 := Finset.card_union_le (R.image F) (R.image (fun t ↦ -F t))
    have h2 : (R.image F).card ≤ R.card := Finset.card_image_le
    have h3 : (R.image (fun t ↦ -F t)).card ≤ R.card := Finset.card_image_le
    exact (Finset.card_insert_le _ _).trans (by omega)
  · rintro (_ | ⟨a,b,hb⟩) he
    · exact Finset.mem_insert_self ..
    have hr : a ∈ R := Multiset.mem_toFinset.mpr ((mem_roots (mt Algebra.norm_eq_zero_iff.mp hu)).mpr
      (by rw [IsRoot,ev_norm hb,show ev hb u = 0 from he,zero_mul]))
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union.mpr
    rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
        (show (Affine.Point.some a b hb).xRep = (F a).xRep from rfl) with e | e
    · exact .inl (Finset.mem_image.mpr ⟨a,hr,e.symm⟩)
    · exact .inr (Finset.mem_image.mpr ⟨a,hr,e.symm⟩)

omit [Infinite k] in
private lemma almost {u : W.CoordinateRing} (hu : u ≠ 0) :
    ∀ᶠ Q in cofinite, atP Q u ≠ 0 := by
  obtain ⟨S,_,hs⟩ := zeros u hu
  exact S.finite_toSet.subset fun a h ↦ hs a (not_not.mp h)

private lemma agree {u v : W.CoordinateRing} (h : ∀ᶠ Q in cofinite, atP Q u = atP Q v) : u = v := by
  letI := pt_inf W
  by_contra e
  obtain ⟨Q,hq,he,hn⟩ := ((eventually_cofinite_ne (0 : W.Point)).and (h.and (almost (sub_ne_zero.mpr e)))).exists
  rcases Q with _ | ⟨a,b,k⟩
  · exact hq rfl
  exact hn (show ev k _ = 0 by rw [map_sub,sub_eq_zero]; exact he)

omit [IsAlgClosed k] [Infinite k] in
private lemma space_finite (W : Affine k) (n : ℕ) : FiniteDimensional k (space W n) := by
  let L : (degreeLT k (n+1) × degreeLT k (n+1)) →ₗ[k] W.CoordinateRing :=
    { toFun := fun x ↦ x.1.val • (1 : W.CoordinateRing) + x.2.val • Y₀ W
      map_add' := by intros; simp [add_smul]; abel
      map_smul' := by intros; simp [smul_add,smul_assoc] }
  apply Submodule.finiteDimensional_of_le (S₂ := L.range)
  intro u hu
  obtain ⟨f,g,rfl⟩ := exists_smul_basis_eq u
  obtain ⟨hf,hg⟩ := (parts _ _ n).mp hu
  have hd (q : k[X]) (h : q.natDegree ≤ n) : q ∈ degreeLT k (n+1) :=
    mem_degreeLT.mpr (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le h))
  refine ⟨(⟨f,hd f (by omega)⟩,⟨g,hd g ?_⟩),rfl⟩
  rcases hg with rfl|h
  · simp
  omega

omit [IsAlgClosed k] [Infinite k] [W.IsElliptic] in
private lemma principal {a b : k} (h : W.Nonsingular a b) (n : ℕ)
    (he : n • Affine.Point.some a b h = 0) :
    ∃ f : W.CoordinateRing, f ≠ 0 ∧ XYIdeal W a (C b) ^ n = Ideal.span {f} := by
  have hh := congrArg Affine.Point.toClass he
  rw [map_nsmul, map_zero, Affine.Point.toClass_some] at hh
  apply (ClassGroup.mk_eq_one_of_coe_ideal (I := (XYIdeal' h)^n) (by
    rw [Units.val_pow_eq_pow_val, FractionalIdeal.coeIdeal_pow, XYIdeal'_eq])).mp
  rw [map_pow]
  exact hh

private lemma opposite (W : Affine k) [W.IsElliptic] :
    ∃ j : W.CoordinateRing →+* W.CoordinateRing, (∀ f, Algebra.norm k[X] (j f) = Algebra.norm k[X] f) ∧
      ∀ a b, Ideal.map j (XYIdeal W a (C b)) ≤ XYIdeal W a (C (W.negY a b)) := by
  let z := -Y₀ W - c W W.a₁ * X₀ W - c W W.a₃
  have hz {a b : k} (h : W.Nonsingular a b) : ev h z = W.negY a b := by
    simp only [z,map_sub,map_neg,map_mul,ev_c,negY]
    simp [ev,Y₀,X₀,CoordinateRing.mk]
  let j := AdjoinRoot.lift (algebraMap k[X] W.CoordinateRing) z
    (show W.polynomial.eval₂ _ z = 0 by
      apply agree
      filter_upwards [eventually_cofinite_ne (0 : W.Point)] with P hp
      rcases P with _ | ⟨a,b,h⟩
      · exact (hp rfl).elim
      change ev h _ = ev h 0
      rw [map_zero, ← eval_map]
      have hc (t : k) : algebraMap k[X] W.CoordinateRing (C t) = c W t := rfl
      have hx : algebraMap k[X] W.CoordinateRing X = X₀ W := rfl
      simp only [polynomial,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
        Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X, map_add,map_mul,map_pow,
        hc,hx,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_sub,hz,ev_c]
      have ex : ev h (X₀ W) = a := by simp [ev,X₀,CoordinateRing.mk]
      rw [ex,add_mul,← add_assoc]
      exact (equation_iff' ..).mp ((nonsingular_neg ..).mpr h).left)
  have jc (q : k[X]) : j (mk W (C q)) = mk W (C q) := by
    change j (AdjoinRoot.mk _ _) = _
    simp [j,CoordinateRing.mk]
  have jy : j (Y₀ W) = z := by simp [j,Y₀,CoordinateRing.mk]
  refine ⟨j, ?_, ?_⟩
  · intro f
    apply Polynomial.funext
    intro a
    obtain ⟨b,h⟩ := fibre W a
    have aux {a b : k} (h : W.Nonsingular a b) : ev h (j f) = ev ((nonsingular_neg ..).mpr h) f := by
      obtain ⟨r,s,rfl⟩ := exists_smul_basis_eq f
      rw [CoordinateRing.smul, CoordinateRing.smul, map_add,map_mul,map_mul,jc,jc,jy,map_one]
      simp only [map_add,map_mul,map_one,hz]
      simp [ev,CoordinateRing.mk]
    rw [ev_norm h,ev_norm h,aux,aux,mul_comm]
    obtain ⟨r,s,rfl⟩ := exists_smul_basis_eq f
    simp only [ev_form, negY_negY]
  · intro a b
    let I := XYIdeal W a (C (W.negY a b))
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    have h1 : XClass W a ∈ I := Ideal.subset_span (by simp)
    have h2 : YClass W (C (W.negY a b)) ∈ I := Ideal.subset_span (by simp)
    rintro x (rfl|hx)
    · exact show j (XClass W a) ∈ I by rw [XClass,jc]; exact h1
    rw [Set.mem_singleton_iff] at hx
    subst x
    change j (YClass W (C b)) ∈ I
    rw [YClass,map_sub,map_sub, jc,show j (mk W Y) = z from jy]
    convert I.sub_mem (I.neg_mem h2) (I.mul_mem_left (c W W.a₁) h1) using 1
    rw [YClass,XClass,map_sub,map_sub,map_sub]
    change z - c W b = -(Y₀ W - c W (W.negY a b)) - c W W.a₁ * (X₀ W - c W a)
    simp only [z,negY,c,map_sub,map_mul,map_neg]
    ring

/-- The p-th power of the point ideal is principal. Comparing with the
opposite point gives the pole order of its generator. -/
private lemma generator {a b : k} (h : W.Nonsingular a b) (n : ℕ)
    (he : n • Affine.Point.some a b h = 0) :
    ∃ f : W.CoordinateRing, f ≠ 0 ∧ wt f = n ∧ XYIdeal W a (C b) ^ n = Ideal.span {f} := by
  have h' := (nonsingular_neg ..).mpr h
  obtain ⟨f,hf,ef⟩ := principal h n he
  obtain ⟨g,hg,eg⟩ := principal h' n (by rw [← Affine.Point.neg_some h,smul_neg,he,neg_zero])
  have assoc : Associated (g*f) (XClass W a ^ n) := by
    rw [← Ideal.span_singleton_eq_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      ← eg,← ef,← mul_pow,XYIdeal_neg_mul h,XIdeal,Ideal.span_singleton_pow]
  have eq : wt g + wt f = n * 2 := by
    rw [← wt_mul hg hf,← wt_x W a,← wt_pow]
    exact le_antisymm (natDegree_le_of_dvd (map_dvd (Algebra.norm k[X]) assoc.dvd)
      (mt Algebra.norm_eq_zero_iff.mp (pow_ne_zero _ (XClass_ne_zero a))))
      (natDegree_le_of_dvd (map_dvd (Algebra.norm k[X]) assoc.symm.dvd)
        (mt Algebra.norm_eq_zero_iff.mp (mul_ne_zero hg hf)))
  obtain ⟨j,hj,hd⟩ := opposite W
  have le {b u v} (hu : u ≠ 0) (eu : XYIdeal W a (C b)^n = Ideal.span {u})
      (ev : XYIdeal W a (C (W.negY a b))^n = Ideal.span {v}) : wt v ≤ wt u := by
    have h0 : Algebra.norm k[X] (j u) ≠ 0 := by rw [hj]; exact mt Algebra.norm_eq_zero_iff.mp hu
    have H : Ideal.map j (Ideal.span {u}) ≤ Ideal.span {v} := by
      rw [← eu,← ev,Ideal.map_pow]
      exact pow_le_pow_left' (hd a b) n
    rw [Ideal.map_span,Set.image_singleton,Ideal.span_singleton_le_span_singleton] at H
    unfold wt
    rw [← hj u]
    exact natDegree_le_of_dvd (map_dvd (Algebra.norm k[X]) H) h0
  have e₁ := le hf ef eg
  have e₂ := le hg eg (by rw [negY_negY]; exact ef : XYIdeal W a (C (W.negY a (W.negY a b)))^n = Ideal.span {f})
  exact ⟨f,hf,by omega,ef⟩
section Weights
omit [IsAlgClosed k] [Infinite k] [W.IsElliptic]

private lemma ev_x {x y : k} (h : W.Nonsingular x y) (a : k) : ev h (XClass W a) = x - a := by
  simp [XClass,ev,CoordinateRing.mk]

private lemma ev_y {x y : k} (h : W.Nonsingular x y) (b : k) : ev h (YClass W (C b)) = y - b := by
  simp [YClass,ev,CoordinateRing.mk]

private lemma wy (W : Affine k) (b : k) : wt (YClass W (C b)) ≤ 3 := by
  have H := (parts (W := W) (C (-b)) 1 3).mpr (by simp)
  rw [CoordinateRing.smul,mul_one,one_smul,map_neg,map_neg,map_neg,add_comm,← sub_eq_add_neg] at H
  rw [YClass,map_sub]
  exact H

private lemma wm {u v : W.CoordinateRing} {m n : ℕ} (h : wt u ≤ m) (g : wt v ≤ n) :
    wt (u*v) ≤ m + n := (wt_prod _ _).trans (Nat.add_le_add h g)

private lemma wc (a : k) {u : W.CoordinateRing} {m : ℕ} (h : wt u ≤ m) : wt (c W a * u) ≤ m :=
  by simpa only [Algebra.smul_def] using (wt_smul a u).trans h

end Weights

private lemma translated_xy {a b : k} (h : W.Nonsingular a b) :
    let I := XYIdeal W a (C b)
    ∃ U V : W.CoordinateRing, U ∈ I^2 ∧ V ∈ I^3 ∧ wt U ≤ 4 ∧ wt V ≤ 6 ∧
      ∀ {x y : k} (t : W.Nonsingular x y), x ≠ a →
        ev t U = (x-a)^2 * W.addX x a (W.slope x a y b) ∧
        ev t V = (x-a)^3 * W.addY x a y (W.slope x a y b) := by
  intro I
  let D := XClass W a
  let B := YClass W (C b)
  have hd : D ∈ I := Ideal.subset_span (by simp [D])
  have hb : B ∈ I := Ideal.subset_span (by simp [B])
  have hd2 : D^2 ∈ I^2 := by rw [sq,sq]; exact Ideal.mul_mem_mul hd hd
  let G := B^2 + c W W.a₁ * (B*D) - (D+c W (3*a+W.a₂)) * D^2
  have hg : G ∈ I^2 := by
    refine (I^2).sub_mem ((I^2).add_mem ?_ ((I^2).mul_mem_left _ ?_)) ((I^2).mul_mem_left _ hd2)
    · rw [sq,sq]; exact Ideal.mul_mem_mul hb hb
    · rw [sq]; exact Ideal.mul_mem_mul hb hd
  have wg : wt G ≤ 3 := by
    have e : G = c W (3*a^2+2*W.a₂*a+W.a₄-W.a₁*b) * D +
        c W (-(2*b+W.a₁*a+W.a₃)) * B := by
      apply agree
      filter_upwards [eventually_cofinite_ne (0 : W.Point)] with Q hq
      rcases Q with _ | ⟨x,y,t⟩
      · exact (hq rfl).elim
      change ev t _ = ev t _
      simp only [G,D,B,map_sub,map_pow,map_add,map_mul,ev_x,ev_y,ev_c]
      linear_combination (equation_iff x y).mp t.left - (equation_iff a b).mp h.left
    rw [e]
    exact wt_add _ _ 3 (wc _ (by rw [wt_x W a]; decide)) (wc _ (wy W b))
  let U := G + c W a * D^2
  have hu : U ∈ I^2 := (I^2).add_mem hg ((I^2).mul_mem_left _ hd2)
  have wd : wt D ≤ 2 := (wt_x W a).le
  have wd2 : wt (D^2) ≤ 4 := by rw [sq]; exact wm wd wd
  have wu : wt U ≤ 4 := wt_add _ _ 4 (wg.trans (by decide)) (wc _ wd2)
  let V := c W (-1) * (G*B) + (c W (-W.a₁) * U + c W (-(b+W.a₃)) * D^2)*D
  have hv : V ∈ I^3 := by
    rw [pow_succ]
    exact (I^2*I).add_mem ((I^2*I).mul_mem_left _ (Ideal.mul_mem_mul hg hb))
      (Ideal.mul_mem_mul ((I^2).add_mem ((I^2).mul_mem_left _ hu) ((I^2).mul_mem_left _ hd2)) hd)
  have wv : wt V ≤ 6 := wt_add _ _ 6 (wc _ (wm wg (wy W b)))
    (wm (wt_add _ _ 4 (wc _ wu) (wc _ wd2)) wd)
  refine ⟨U,V,hu,hv,wu,wv,?_⟩
  intro x y t hx
  simp only [U,V,G,D,B,map_add,map_mul,map_pow,map_sub,ev_c,ev_x,ev_y,slope_of_X_ne hx,
    addY,negAddY,negY,addX]
  constructor <;> field_simp <;> ring

/-- Clear denominators with (X-a)^n. The numerator of a translated section lies
in the n-th power of the ideal of (a,b). Multiplying by f supplies the opposite
ideal power, so that division is exact in the coordinate ring. -/
private lemma translate {a b : k} (h : W.Nonsingular a b) (n : ℕ)
    {f : W.CoordinateRing} (hf : wt f = n) (hI : f ∈ XYIdeal W a (C (W.negY a b)) ^ n)
    (g : W.CoordinateRing) (hg : wt g ≤ n) :
    ∃ w : W.CoordinateRing, wt w ≤ n ∧ ∀ {x y : k} (t : W.Nonsingular x y), x ≠ a →
      ev t w = ev t f * atP (Affine.Point.some _ _ t + Affine.Point.some _ _ h) g := by
  let I := XYIdeal W a (C b)
  let D := XClass W a
  let R (v : W.CoordinateRing) := ∃ w : W.CoordinateRing, w ∈ I^n ∧ wt w ≤ 2*n ∧
    ∀ {x y : k} (t : W.Nonsingular x y), x ≠ a →
      ev t w = (x-a)^n * atP (Affine.Point.some _ _ t + Affine.Point.some _ _ h) v
  have add {u v} (hu : R u) (hv : R v) : R (u+v) := by
    obtain ⟨r,hr,wr,er⟩ := hu
    obtain ⟨s,hs,ws,es⟩ := hv
    refine ⟨r+s,(I^n).add_mem hr hs,wt_add _ _ _ wr ws,?_⟩
    intro x y t hx
    rw [map_add,er t hx,es t hx,Affine.Point.add_of_X_ne hx]
    simp only [atP,map_add,mul_add]
  obtain ⟨U,V,hu,hv,wu,wv,eu⟩ := translated_xy h
  have hd : D ∈ I := Ideal.subset_span (by simp [D])
  have mono (r : k) (i j : ℕ) (hij : 2*i+3*j ≤ n) :
      R (mk W (C (C r * X^i)) * (Y₀ W)^j) := by
    let m := n - (2*i+3*j)
    have e : 2*i+3*j+m = n := by omega
    refine ⟨c W r * (U^i * V^j * D^m), (I^n).mul_mem_left _ ?_, wc _ ?_, ?_⟩
    · have mem := Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow hu i)
        (Ideal.pow_mem_pow hv j)) (Ideal.pow_mem_pow hd m)
      rwa [← pow_mul,← pow_mul,← pow_add,← pow_add,e] at mem
    · refine (wt_prod _ _).trans ?_
      apply le_trans (Nat.add_le_add_right (wt_prod _ _) _)
      rw [wt_pow,wt_pow,wt_pow,wt_x W a]
      have u := Nat.mul_le_mul_left i wu
      have v := Nat.mul_le_mul_left j wv
      omega
    · intro x y t hx
      rw [map_mul,ev_c,map_mul,map_mul,map_pow,map_pow,map_pow,ev_x,(eu t hx).1,
        (eu t hx).2,Affine.Point.add_of_X_ne hx,← e]
      simp only [atP, map_mul,map_pow]
      have ex {x y} (l : W.Nonsingular x y) : ev l (mk W (C (C r))) = r := ev_c l r
      have ex' {x y} (l : W.Nonsingular x y) : ev l (mk W (C X)) = x := by simp [ev,CoordinateRing.mk]
      have ey {x y} (l : W.Nonsingular x y) : ev l (Y₀ W) = y := by simp [Y₀,ev,CoordinateRing.mk]
      simp only [ex,ex',ey,pow_add,pow_mul,mul_pow]
      ring
  have poly (d : k[X]) (j : ℕ) (hd : 2*d.natDegree+3*j ≤ n) :
      R (mk W (C d) * (Y₀ W)^j) := by
    refine induction_with_natDegree_le (fun q ↦ R (mk W (C q) * (Y₀ W)^j)) d.natDegree
      ?_ (fun i r _ hi ↦ mono r i j (by omega)) ?_ d le_rfl
    · simp only [map_zero,zero_mul]
      refine ⟨0,(I^n).zero_mem,by simp [wt],?_⟩
      intro x y t hx
      rw [Affine.Point.add_of_X_ne hx]; simp [atP]
    · intro u v _ _ hr hs
      rw [map_add,map_add,add_mul]
      exact add hr hs
  have H : R g := by
    obtain ⟨d,e,rfl⟩ := exists_smul_basis_eq g
    obtain ⟨hd,he⟩ := (parts _ _ _).mp hg
    have h₁ := poly d 0 (by omega)
    rw [pow_zero,mul_one] at h₁
    rw [CoordinateRing.smul,mul_one]
    rcases he with rfl|he
    · rwa [zero_smul,add_zero]
    have h₂ := poly e 1 (by omega)
    rw [pow_one] at h₂
    rw [CoordinateRing.smul]
    exact add h₁ h₂
  obtain ⟨r,hr,wr,er⟩ := H
  have dvd : D^n ∣ f*r := by
    have m := Ideal.mul_mem_mul hI hr
    rw [← mul_pow,show XYIdeal W a (C (W.negY a b)) * I = _ from XYIdeal_neg_mul h,
      XIdeal,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at m
    exact m
  obtain ⟨w,hw⟩ := dvd
  refine ⟨w,?_,?_⟩
  · by_cases hw0 : w = 0
    · simp [hw0,wt]
    have l := wt_prod f r
    rw [hw,wt_mul (pow_ne_zero _ (XClass_ne_zero a)) hw0,wt_pow,wt_x,hf] at l
    omega
  · intro x y t hx
    have e := congrArg (ev t) hw
    rw [map_mul,map_mul,map_pow,ev_x,er t hx] at e
    exact mul_left_cancel₀ (pow_ne_zero n (sub_ne_zero.mpr hx)) (by rw [← e]; ring)

variable {n : ℕ}

private def oneSec (W : Affine k) (n : ℕ) : space W n :=
  ⟨1,by change wt _ ≤ n; simp [wt]⟩

omit [IsAlgClosed k] [Infinite k] [W.IsElliptic] in
private lemma sec_eq {u v : space W n} (h : u.val = v.val) : u = v := Subtype.ext h

private abbrev valAt (P : W.Point) (u : space W n) := atP P u.val

omit [IsAlgClosed k] [Infinite k] [W.IsElliptic] in
private lemma val_smul (P : W.Point) (a : k) (u : space W n) :
    valAt P (a • u) = a * valAt P u := by
  rcases P with _ | ⟨x,y,t⟩
  · exact (mul_zero a).symm
  change ev t (a • u.val) = _
  rw [Algebra.smul_def,map_mul,ev_c]
  rfl

omit [IsAlgClosed k] [Infinite k] [W.IsElliptic] in
private lemma val_add (P : W.Point) (u v : space W n) :
    valAt P (u+v) = valAt P u + valAt P v := by
  rcases P with _ | ⟨x,y,t⟩
  · exact (zero_add _).symm
  exact map_add (ev t) _ _

private lemma unique {u v : space W n} (h : ∀ᶠ Q in cofinite, valAt Q u = valAt Q v) :
    u = v := sec_eq (agree h)

/-- Lift translation to the space of bounded functions, allowing a common
multiplier. Identities outside finite sets suffice for uniqueness. -/
private def Shift (P : W.Point) (A : Module.End k (space W n)) : Prop :=
  ∃ z : W.Point → k, (∀ᶠ Q in cofinite, z Q ≠ 0) ∧
    ∀ u, ∀ᶠ Q in cofinite, valAt Q (A u) = z Q * valAt (Q+P) u

private lemma Shift.inj {P : W.Point} {A : Module.End k (space W n)} (h : Shift P A) :
    Function.Injective A := by
  obtain ⟨z,hz,he⟩ := h
  intro u v e
  apply unique
  have t : Tendsto (fun Q ↦ Q - P) cofinite cofinite :=
    (Equiv.subRight P).injective.tendsto_cofinite
  filter_upwards [t.eventually hz,t.eventually (he u),t.eventually (he v)] with Q hn hu hv
  rw [e,hv] at hu
  simpa using (mul_left_cancel₀ hn hu).symm

omit [IsAlgClosed k] [Infinite k] [W.IsElliptic] in
private lemma Shift.mul {P Q : W.Point} {A B : Module.End k (space W n)}
    (h : Shift P A) (j : Shift Q B) : Shift (P+Q) (A*B) := by
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨w,hw,hf⟩ := j
  have t : Tendsto (fun x ↦ x + P) cofinite cofinite :=
    (Equiv.addRight P).injective.tendsto_cofinite
  refine ⟨fun x ↦ z x * w (x+P), ?_, fun u ↦ ?_⟩
  · filter_upwards [hz,t.eventually hw] with x a b using mul_ne_zero a b
  filter_upwards [he (B u), t.eventually (hf u)] with x a b
  rw [Module.End.mul_apply,a,b,add_assoc,mul_assoc]

omit [IsAlgClosed k] [Infinite k] [W.IsElliptic] in
private lemma nontriv (W : Affine k) (n : ℕ) : Nontrivial (space W n) :=
  ⟨oneSec W n,0,fun e ↦ one_ne_zero (congrArg Subtype.val e)⟩

private lemma scalar {A : Module.End k (space W n)} (h : Shift 0 A) :
    ∃ a : k, a ≠ 0 ∧ A = a • (1 : Module.End k (space W n)) := by
  letI := pt_inf W
  letI := nontriv W n
  letI := space_finite W n
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨a,ha⟩ := A.exists_eigenvalue
  obtain ⟨u,hu,hn⟩ := ha.exists_hasEigenvector
  have e : A u = a • u := Module.End.mem_eigenspace_iff.mp hu
  have ea : ∀ᶠ Q in cofinite, z Q = a := by
    filter_upwards [he u, almost (u := u.val) (fun t ↦ hn (Subtype.ext t))] with Q eq ne
    rw [add_zero,e,val_smul] at eq
    exact mul_right_cancel₀ ne eq.symm
  obtain ⟨Q,hq,eq⟩ := (hz.and ea).exists
  refine ⟨a,eq ▸ hq,LinearMap.ext fun v ↦ unique ?_⟩
  filter_upwards [ea,he v] with x ex ev
  rw [ev,ex,add_zero,LinearMap.smul_apply,Module.End.one_apply,val_smul]

private lemma lifts (P : W.Point) (hp : n • P = 0) (_hn : 0 < n) :
    ∃ A : Module.End k (space W n), Shift P A ∧ (P ≠ 0 →
      ∃ z : W.CoordinateRing, wt z = n ∧ ∀ u, ∀ Q : W.Point, Q ≠ 0 → Q ≠ P → Q ≠ -P →
        valAt Q (A u) = atP Q z * valAt (Q+P) u) := by
  rcases P with _ | ⟨a,b,h⟩
  · refine ⟨1,⟨fun _ ↦ 1,Eventually.of_forall fun _ ↦ one_ne_zero,fun u ↦
      Eventually.of_forall fun Q ↦ ?_⟩,fun t ↦ (t rfl).elim⟩
    rw [← Affine.Point.zero_def,add_zero,one_mul,Module.End.one_apply]
  let P := Affine.Point.some a b h
  obtain ⟨z,hz,wz,ez⟩ := generator ((nonsingular_neg ..).mpr h) n
    (by rw [← Affine.Point.neg_some h,smul_neg,hp,neg_zero])
  have hm : z ∈ XYIdeal W a (C (W.negY a b)) ^ n := by rw [ez]; exact Ideal.mem_span_singleton_self _
  have H (u : space W n) : ∃ v : space W n, ∀ Q : W.Point, Q ≠ 0 → Q ≠ P → Q ≠ -P →
      valAt Q v = atP Q z * valAt (Q+P) u := by
    obtain ⟨w,hw,ew⟩ := translate h n wz hm u.val u.property
    refine ⟨⟨w,hw⟩,?_⟩
    rintro (_ | ⟨x,y,t⟩) h0 he hf
    · exact (h0 rfl).elim
    apply ew t
    intro hx
    subst x
    exact (Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
      (show (Affine.Point.some _ _ t).xRep = P.xRep from rfl)).elim he hf
  choose A hA using H
  have H' (u : space W n) :
      ∀ᶠ Q in cofinite, valAt Q (A u) = atP Q z * valAt (Q+P) u := by
    filter_upwards [eventually_cofinite_ne 0,eventually_cofinite_ne P,
      eventually_cofinite_ne (-P)] with Q e f g using hA u Q e f g
  let B : Module.End k (space W n) :=
    { toFun := A
      map_add' := by
        intro u v
        apply unique
        filter_upwards [H' (u+v),H' u,H' v] with Q e f g
        rw [val_add,e,f,g,val_add,mul_add]
      map_smul' := by
        intro a u
        apply unique
        filter_upwards [H' (a • u),H' u] with Q e f
        rw [RingHom.id_apply,val_smul,e,f,val_smul,mul_left_comm] }
  exact ⟨B,⟨fun Q ↦ atP Q z,almost hz,H'⟩,fun _ ↦ ⟨z,wz,hA⟩⟩

private lemma prop_shift {P : W.Point} {A B : Module.End k (space W n)} (ha : Shift P A)
    (hb : Shift P B) (hp : n • P = 0) (hn : 0 < n) :
    ∃ a : k, a ≠ 0 ∧ A = a • B := by
  obtain ⟨C,hc,_⟩ := lifts (-P) (by rw [smul_neg,hp,neg_zero]) hn
  obtain ⟨a,an,ea⟩ := scalar (show Shift 0 (C*A) by simpa only [neg_add_cancel] using hc.mul ha)
  obtain ⟨b,bn,eb⟩ := scalar (show Shift 0 (C*B) by simpa only [neg_add_cancel] using hc.mul hb)
  refine ⟨a/b,div_ne_zero an bn,LinearMap.ext fun u ↦ hc.inj ?_⟩
  rw [LinearMap.smul_apply,map_smul,← Module.End.mul_apply,← Module.End.mul_apply C B,
    ea,eb,LinearMap.smul_apply,LinearMap.smul_apply,smul_smul,div_mul_cancel₀ _ bn]

private lemma scalar_unique {P : W.Point} {A : Module.End k (space W n)} (h : Shift P A)
    {a b : k} (e : a • A = b • A) : a = b := by
  have hn : A (oneSec W n) ≠ 0 := fun he ↦
    one_ne_zero (congrArg Subtype.val (h.inj (he.trans (map_zero A).symm)))
  exact smul_left_injective k hn (DFunLike.congr_fun e (oneSec W n))

private def Factor (n : ℕ) (P Q : W.Point) (a : k) : Prop :=
  ∀ A B : Module.End k (space W n), Shift P A → Shift Q B → A*B = a • (B*A)

private lemma factor_exists {P Q : W.Point} (hp : n • P = 0) (hq : n • Q = 0) (hn : 0 < n) :
    ∃ a : k, a ≠ 0 ∧ Factor n P Q a := by
  obtain ⟨A,ha,_⟩ := lifts P hp hn
  obtain ⟨B,hb,_⟩ := lifts Q hq hn
  obtain ⟨a,he,h⟩ := prop_shift (ha.mul hb) (by rw [add_comm]; exact hb.mul ha)
    (by rw [smul_add,hp,hq,zero_add]) hn
  refine ⟨a,he,fun X₁ X₂ hx hy ↦ ?_⟩
  obtain ⟨x,_,rfl⟩ := prop_shift hx ha hp hn
  obtain ⟨y,_,rfl⟩ := prop_shift hy hb hq hn
  rw [smul_mul_assoc,mul_smul_comm,h,smul_mul_assoc,mul_smul_comm]
  simp only [smul_smul]
  ring_nf

variable {G : Type} [AddCommGroup G]

private lemma factors (i : G →+ W.Point) (hp : ∀ x, n • i x = 0) (hn : 0 < n) :
    ∃ e : G → G → k, (∀ x y, Factor n (i x) (i y) (e x y)) ∧
    (∀ x, e x x = 1) ∧ (∀ x y z, e (x+y) z = e x z * e y z) ∧
    (∀ x y z, e x (y+z) = e x y * e x z) := by
  choose e _ he using fun x y ↦ factor_exists (hp x) (hp y) hn
  choose A hA _ using fun x ↦ lifts _ (hp x) hn
  refine ⟨e,he,?_,?_,?_⟩
  · intro x
    apply scalar_unique ((hA x).mul (hA x))
    rw [one_smul,← he x x _ _ (hA x) (hA x)]
  · intro x y z
    apply scalar_unique ((hA z).mul ((hA x).mul (hA y)))
    rw [← he (x+y) z _ _ (by rw [map_add]; exact (hA x).mul (hA y)) (hA z),
      mul_assoc,he y z _ _ (hA y) (hA z),mul_smul_comm,← mul_assoc,he x z _ _ (hA x) (hA z),
      smul_mul_assoc,smul_smul,mul_comm (e y z),mul_assoc]
  · intro x y z
    apply scalar_unique (((hA y).mul (hA z)).mul (hA x))
    rw [← he x (y+z) _ _ (hA x) (by rw [map_add]; exact (hA y).mul (hA z)),
      ← mul_assoc,he x y _ _ (hA x) (hA y),smul_mul_assoc,mul_assoc,he x z _ _ (hA x) (hA z),
      mul_smul_comm,smul_smul,← mul_assoc]

omit [Infinite k] [AddCommGroup G] in
private lemma common {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Nontrivial V] [Finite G] (A : G → Module.End k V)
    (hc : ∀ i j, A i * A j = A j * A i) :
    ∃ u : V, u ≠ 0 ∧ ∀ i, ∃ a : k, A i u = a • u := by
  letI := Fintype.ofFinite G
  suffices ∀ s : Finset G, ∃ U : Submodule k V, (∃ u : U, u ≠ 0) ∧
      (∀ i, ∀ u ∈ U, A i u ∈ U) ∧ ∀ i ∈ s, ∃ a : k, ∀ u ∈ U, A i u = a • u by
    obtain ⟨U,⟨u,hu⟩,_,h⟩ := this Finset.univ
    refine ⟨u,fun e ↦ hu (Subtype.ext e),fun i ↦ ?_⟩
    obtain ⟨a,ha⟩ := h i (Finset.mem_univ i)
    exact ⟨a,ha u u.property⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨u,hu⟩ := exists_ne (0 : V)
    exact ⟨⊤,⟨⟨u,trivial⟩,fun e ↦ hu (congrArg Subtype.val e)⟩,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨U,⟨u,hu⟩,hU,h⟩ := ih
    letI : Nontrivial U := ⟨u,0,hu⟩
    let B : Module.End k U := (A j).restrict (fun {x} hx ↦ hU j x hx)
    obtain ⟨a,ha⟩ := B.exists_eigenvalue
    obtain ⟨v,hv,hv0⟩ := ha.exists_hasEigenvector
    have e : A j v.val = a • v.val := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv)
    refine ⟨U ⊓ Module.End.eigenspace (A j) a, ⟨⟨v, v.property, Module.End.mem_eigenspace_iff.mpr e⟩,
      fun eq ↦ hv0 (Subtype.ext (congrArg (fun x : ↥(U ⊓ Module.End.eigenspace (A j) a) ↦ x.val) eq))⟩,?_,?_⟩
    · intro i x hx
      refine ⟨hU i x hx.1,Module.End.mem_eigenspace_iff.mpr ?_⟩
      rw [← Module.End.mul_apply,hc,Module.End.mul_apply,
        Module.End.mem_eigenspace_iff.mp hx.2,map_smul]
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact ⟨a,fun x hx ↦ Module.End.mem_eigenspace_iff.mp hx.2⟩
      obtain ⟨b,hb⟩ := h i hi
      exact ⟨b,fun x hx ↦ hb x hx.1⟩

omit [Infinite k] in
private lemma has_zero {f : W.CoordinateRing} (hf : wt f ≠ 0) :
    ∃ Q : W.Point, Q ≠ 0 ∧ atP Q f = 0 := by
  obtain ⟨a,h⟩ := IsAlgClosed.exists_root (Algebra.norm k[X] f)
    (fun t ↦ hf (natDegree_eq_of_degree_eq_some t))
  obtain ⟨b,hb⟩ := fibre W a
  rw [IsRoot,ev_norm hb] at h
  rcases mul_eq_zero.mp h with e|e
  · exact ⟨_,Affine.Point.some_ne_zero hb,e⟩
  · exact ⟨_,Affine.Point.some_ne_zero ((nonsingular_neg ..).mpr hb),e⟩

/-- If the lifts commuted, a common eigenfunction would have zeros throughout
a torsion orbit, with at most one exceptional translation besides the origin.
The norm of a nonzero section has degree at most n. -/
private lemma nontrivial_factor [Finite G] (i : G →+ W.Point) (hi : Function.Injective i)
    (hc : Nat.card G = n^2) (hn : 5 ≤ n) (ho : Odd n) (hp : ∀ x, n • i x = 0)
    (e : G → G → k) (he : ∀ x y, Factor n (i x) (i y) (e x y)) :
    ∃ x y, e x y ≠ 1 := by
  by_contra! h
  letI := Fintype.ofFinite G
  letI := space_finite W n
  letI := nontriv W n
  letI := pt_inf W
  rw [Nat.card_eq_fintype_card] at hc
  haveI : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hc]; nlinarith)
  choose A hA hA' using fun x ↦ lifts _ (hp x) (by omega)
  obtain ⟨u,hu,H⟩ := common A (fun x y ↦ by
    rw [he x y _ _ (hA x) (hA y),h,one_smul])
  have hu0 : u.val ≠ 0 := fun t ↦ hu (Subtype.ext t)
  have hw : wt u.val ≠ 0 := by
    intro w
    obtain ⟨a,ha⟩ := wt_const _ w
    have an : a ≠ 0 := fun t ↦ hu0 (by rw [ha,t]; exact map_zero _)
    obtain ⟨x,hx⟩ := exists_ne (0 : G)
    obtain ⟨z,wz,hz⟩ := hA' x (fun t ↦ hx (hi (t.trans (map_zero i).symm)))
    obtain ⟨b,hb⟩ := H x
    have hval (Q : W.Point) (hq : Q ≠ 0) : valAt Q u = a := by
      rcases Q with _|⟨s,t,l⟩
      · exact (hq rfl).elim
      change ev l u.val = _
      rw [ha,ev_c]
    have ez : z = c W b := by
      apply agree
      filter_upwards [eventually_cofinite_ne 0,eventually_cofinite_ne (i x),
        eventually_cofinite_ne (-i x)] with Q h0 h1 h2
      have eq := hz u Q h0 h1 h2
      rw [hb,val_smul,hval Q h0,hval _ (mt eq_neg_of_add_eq_zero_left h2)] at eq
      have : atP Q (c W b) = b := by
        rcases Q with _ | ⟨s,t,l⟩
        · exact (h0 rfl).elim
        exact ev_c l b
      rw [this]
      exact mul_right_cancel₀ an eq.symm
    rw [ez,wt_c] at wz
    omega
  obtain ⟨Q,hQ,hf⟩ := has_zero hw
  obtain ⟨S,hs,hs'⟩ := zeros _ hu0
  obtain ⟨m,hm⟩ := ho
  let Z := ((m+1 : ℕ) • Q)
  have count (x : G) : Q - i x ∈ insert Z S := by
    by_cases hx : i x = 0
    · rw [hx,sub_zero]
      exact Finset.mem_insert_of_mem (hs' Q hf)
    obtain ⟨z,_,hz⟩ := hA' x hx
    by_cases h0 : Q - i x = 0
    · exact Finset.mem_insert_of_mem (hs' _ (by rw [h0]; rfl))
    by_cases h1 : Q - i x = i x
    · have eq : Q = 2 • i x := by rw [two_smul]; exact sub_eq_iff_eq_add.mp h1
      have eZ : Z = i x := by
        unfold Z
        rw [eq,← mul_smul,show (m+1)*2 = n+1 by omega,add_smul,hp,one_smul,zero_add]
      rw [h1,eZ]; exact Finset.mem_insert_self ..
    have h2 : Q - i x ≠ -i x := fun t ↦ hQ (by simpa using sub_eq_iff_eq_add.mp t)
    obtain ⟨a,ha⟩ := H x
    have an : a ≠ 0 := by
      intro h0
      rw [h0,zero_smul] at ha
      exact hu ((hA x).inj (ha.trans (map_zero _).symm))
    have eq := hz u _ h0 h1 h2
    rw [ha,val_smul,sub_add_cancel,show valAt Q u = 0 from hf,mul_zero] at eq
    exact Finset.mem_insert_of_mem (hs' _ ((mul_eq_zero.mp eq).resolve_left an))
  have hb : Fintype.card G ≤ (insert Z S).card := by
    let L (x : G) : ↥(insert Z S) := ⟨Q-i x,count x⟩
    simpa using Fintype.card_le_of_injective L
      (fun x y t ↦ hi (sub_right_inj.mp (show Q - i x = Q - i y from congrArg Subtype.val t)))
  have := Finset.card_insert_le Z S
  have hu' : wt u.val ≤ n := u.property
  nlinarith

private def Stable (W : Affine k) (n : ℕ) (σ : W.Point ≃+ W.Point) (g : k ≃+* k) : Prop :=
  ∀ u : space W n, ∃ v : space W n, ∀ Q, valAt (σ Q) v = g (valAt Q u)

private lemma map_factor (σ : W.Point ≃+ W.Point) (g : k ≃+* k)
    (hg : Stable W n σ g) (hj : Stable W n σ.symm g.symm)
    {P Q : W.Point} (hp : n • P = 0) (hq : n • Q = 0) (hn : 0 < n)
    {a b : k} (ha : Factor n P Q a) (hb : Factor n (σ P) (σ Q) b) : b = g a := by
  choose F hF using hg
  choose J hJ using hj
  have l (u) : J (F u) = u := unique (Eventually.of_forall fun T ↦ by
    simpa only [AddEquiv.symm_apply_apply,hF,RingEquiv.symm_apply_apply] using hJ (F u) (σ T))
  have r (u) : F (J u) = u := unique (Eventually.of_forall fun T ↦ by
    simpa only [AddEquiv.apply_symm_apply,hJ,RingEquiv.apply_symm_apply] using hF (J u) (σ.symm T))
  have addF (u v) : F (u+v) = F u + F v := by
    apply unique
    apply Eventually.of_forall
    intro T
    obtain ⟨t,rfl⟩ := σ.surjective T
    rw [hF,val_add,val_add,hF,hF,map_add]
  have mulF (a : k) (u) : F (a • u) = g a • F u := by
    apply unique
    apply Eventually.of_forall
    intro T
    obtain ⟨t,rfl⟩ := σ.surjective T
    rw [hF,val_smul,val_smul,hF,map_mul]
  have addJ (u v) : J (u+v) = J u + J v :=
    Function.LeftInverse.injective l (by rw [addF,r,r,r])
  have mulJ (a : k) (u) : J (a • u) = g.symm a • J u :=
    Function.LeftInverse.injective l (by rw [mulF,r,r,RingEquiv.apply_symm_apply])
  let Cj (A : Module.End k (space W n)) : Module.End k (space W n) :=
    { toFun := fun u ↦ F (A (J u))
      map_add' := by intros; rw [addJ,map_add,addF]
      map_smul' := by intros; rw [mulJ,map_smul,mulF,RingEquiv.apply_symm_apply,RingHom.id_apply] }
  have trans {P : W.Point} {A : Module.End k (space W n)} (H : Shift P A) : Shift (σ P) (Cj A) := by
    obtain ⟨z,hz,he⟩ := H
    have t := σ.symm.injective.tendsto_cofinite
    refine ⟨fun T ↦ g (z (σ.symm T)),?_,fun u ↦ ?_⟩
    · filter_upwards [t.eventually hz] with T e using (map_ne_zero_iff g g.injective).mpr e
    filter_upwards [t.eventually (he (J u))] with T e
    obtain ⟨s,rfl⟩ := σ.surjective T
    change valAt (σ s) (F (A (J u))) = _
    rw [AddEquiv.symm_apply_apply] at e
    rw [hF,e,map_mul,← hF,r,map_add,AddEquiv.symm_apply_apply]
  obtain ⟨A,hA,_⟩ := lifts P hp hn
  obtain ⟨B,hB,_⟩ := lifts Q hq hn
  apply scalar_unique ((trans hB).mul (trans hA))
  rw [← hb _ _ (trans hA) (trans hB)]
  apply LinearMap.ext
  intro u
  change F (A (J (F (B (J u))))) = g a • F (B (J (F (A (J u)))))
  rw [l,l,← Module.End.mul_apply,ha A B hA hB,LinearMap.smul_apply,mulF]
  rfl

omit [IsAlgClosed k] [Infinite k] [W.IsElliptic] in
private lemma stable (n : ℕ) (σ : W.Point ≃+ W.Point) (g : k ≃+* k)
    (hσ : ∀ {a b} (h : W.Nonsingular a b), ∃ h' : W.Nonsingular (g a) (g b),
      σ (Affine.Point.some _ _ h) = Affine.Point.some _ _ h') : Stable W n σ g := by
  rintro ⟨u,hu⟩
  obtain ⟨f,d,rfl⟩ := exists_smul_basis_eq u
  have ht : wt ((f.map g.toRingHom) • (1 : W.CoordinateRing) + (d.map g.toRingHom) • Y₀ W) ≤ n := by
    obtain ⟨hf,hd⟩ := (parts _ _ _).mp hu
    rw [parts,natDegree_map_eq_of_injective g.injective,natDegree_map_eq_of_injective g.injective]
    exact ⟨hf,hd.imp_left (fun t ↦ by rw [t,Polynomial.map_zero])⟩
  refine ⟨⟨_,ht⟩,?_⟩
  rintro (_|⟨x,y,h⟩)
  · rw [← Affine.Point.zero_def,map_zero]; exact (map_zero g).symm
  obtain ⟨t,ht⟩ := hσ h
  rw [ht]
  change ev t _ = g (ev h _)
  rw [ev_form,ev_form,Polynomial.eval_map,Polynomial.eval_map]
  change eval₂ g.toRingHom (g.toRingHom x) f + eval₂ g.toRingHom (g.toRingHom x) d * g y = _
  rw [eval₂_at_apply,eval₂_at_apply,map_add,map_mul]
  rfl

private lemma twist (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ)
    (g : Field.absoluteGaloisGroup ℚ) :
    let W := E.map (algebraMap ℚ (AlgebraicClosure ℚ))
    ∃ σ : W.toAffine.Point ≃+ W.toAffine.Point, (∀ P, σ P = WeierstrassCurve.Points.map E g.toAlgHom P) ∧
      Stable W.toAffine n σ g.toRingEquiv ∧ Stable W.toAffine n σ.symm g.toRingEquiv.symm := by
  let W := E.map (algebraMap ℚ (AlgebraicClosure ℚ))
  let σ : W.toAffine.Point ≃+ W.toAffine.Point :=
    { toFun := Points.map E g.toAlgHom
      invFun := Points.map E g.symm.toAlgHom
      left_inv := by
        rintro (_|⟨x,y,h⟩)
        · rfl
        change Affine.Point.some (g.symm (g x)) (g.symm (g y)) _ = Affine.Point.some x y _
        rw [Affine.Point.some.injEq]
        exact ⟨g.symm_apply_apply x,g.symm_apply_apply y⟩
      right_inv := by
        rintro (_|⟨x,y,h⟩)
        · rfl
        change Affine.Point.some (g (g.symm x)) (g (g.symm y)) _ = Affine.Point.some x y _
        rw [Affine.Point.some.injEq]
        exact ⟨g.apply_symm_apply x,g.apply_symm_apply y⟩
      map_add' := map_add _ }
  exact ⟨σ,fun _ ↦ rfl, stable _ _ _ (fun h ↦ ⟨_,Affine.Point.map_some (W' := E) g.toAlgHom h⟩),
    stable _ _ _ (fun h ↦ ⟨_,Affine.Point.map_some (W' := E) g.symm.toAlgHom h⟩)⟩

omit [IsAlgClosed k] [Infinite k] in
private lemma bundle {e : G → G → k} (h₁ : ∀ x, e x x = 1)
    (h₂ : ∀ x y z, e (x+y) z = e x z * e y z)
    (h₃ : ∀ x y z, e x (y+z) = e x y * e x z)
    (hp : ∀ x : G, n • x = 0) :
    ∃ b : G →+ G →+ Additive (rootsOfUnity n k), ∀ x y,
      (((b x y).toMul : kˣ) : k) = e x y := by
  have h0 (x) : e 0 x = 1 := by simpa [h₁] using (h₂ 0 x x).symm
  have h0' (x) : e x 0 = 1 := by simpa [h₁] using (h₃ x 0 x).symm
  have pow (x y) : e x y ^ n = 1 := by
    have H (m : ℕ) : e x y ^ m = e (m • x) y := by
      induction m with
      | zero => rw [pow_zero,zero_smul,h0]
      | succ m ih => rw [pow_succ,ih,succ_nsmul,h₂]
    rw [H,hp,h0]
  have nz (x y) : e x y ≠ 0 := fun t ↦ by
    have h := h₂ x (-x) y
    rw [add_neg_cancel,h0,t,zero_mul] at h
    exact one_ne_zero h
  let U (x y : G) : Additive (rootsOfUnity n k) :=
    Additive.ofMul ⟨Units.mk0 (e x y) (nz x y), by
      change (Units.mk0 (e x y) _) ^ n = 1
      apply Units.ext
      exact pow _ _⟩
  have ext {x y : Additive (rootsOfUnity n k)}
      (h : ((x.toMul : kˣ) : k) = ((y.toMul : kˣ) : k)) : x = y :=
    Additive.toMul.injective (Subtype.ext (Units.ext h))
  let B (x : G) : G →+ Additive (rootsOfUnity n k) :=
    { toFun := U x
      map_zero' := ext (h0' x)
      map_add' := fun y z ↦ ext (h₃ x y z) }
  refine ⟨{ toFun := B
            map_zero' := AddMonoidHom.ext (fun x ↦ ext (h0 x))
            map_add' := fun x y ↦ AddMonoidHom.ext fun z ↦ ext (h₂ x y z) },fun _ _ ↦ rfl⟩

/-- The commutator pairing from translations of functions with pole order
at most p at infinity. The zero count forces a nontrivial commutator. -/
lemma pairing (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (ho : Odd p) :
    HasWeilPairing (E.galoisRep p (by omega)) := by
  let W := E.map (algebraMap ℚ (AlgebraicClosure ℚ))
  let V := E.AbsoluteTorsion p
  haveI : Finite V := W.n_torsion_finite (by omega : 0 < p)
  have hc : Nat.card V = p^2 := W.n_torsion_card (n := p) (Nat.cast_ne_zero.mpr (by omega))
  let i : V →+ W.toAffine.Point :=
    { toFun := fun x ↦ x.val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hV (x : V) : p • x = 0 := by
    apply Subtype.ext
    have h := (Submodule.mem_torsionBy_iff _ _).mp x.property
    rw [natCast_zsmul] at h
    exact h
  have ht (x : V) : p • i x = 0 := by rw [← map_nsmul,hV,map_zero]
  obtain ⟨e,he,h₁,h₂,h₃⟩ := factors i ht (by omega)
  obtain ⟨x,y,hxy⟩ := nontrivial_factor i (fun _ _ ↦ Subtype.ext) hc hp ho ht e he
  obtain ⟨b,hb⟩ := bundle h₁ h₂ h₃ hV
  refine ⟨b,fun z ↦ ?_,⟨x,y,?_⟩,fun g r s ↦ ?_⟩
  · apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact (hb z z).trans (h₁ z)
  · intro h
    apply hxy
    rw [← hb,h]
    rfl
  · rw [hb,hb]
    obtain ⟨σ,hσ,hg,hj⟩ := twist E p g
    apply map_factor σ g.toRingEquiv hg hj (ht r) (ht s) (by omega) (he r s)
    erw [hσ,hσ]
    exact he (E.galoisRep p (by omega) g r) (E.galoisRep p (by omega) g s)

end
end Theta

/-- The determinant of the Frey representation is the mod p cyclotomic character. -/
lemma cyclotomic_determinant :
    haveI : Fact P.p.Prime := ⟨P.pp⟩
    ∀ g : Field.absoluteGaloisGroup ℚ, (P.freyCurve.galoisRep P.p P.hppos).det g =
      algebraMap ℤ_[P.p] (ZMod P.p) (cyclotomicCharacter (AlgebraicClosure ℚ) P.p g.toRingEquiv) := by
  letI : Fact P.p.Prime := ⟨P.pp⟩
  exact det_of_pairing (torsion_rank P) _ (Theta.pairing P.freyCurve P.p P.hp5 P.hp_odd)

section Two

open scoped Classical

local notation "Γ₂" => Field.absoluteGaloisGroup ℚ_[2]
local notation "I₂" => AddSubgroup.inertia
  (Submodule.toAddSubgroup (IsLocalRing.maximalIdeal Z2bar) : AddSubgroup Z2bar) Γ₂
local notation "ρ₂" => GaloisRep.map (P.freyCurve.galoisRep P.p P.hppos) (algebraMap ℚ ℚ_[2])

/-- The unramified sign quotient at two, obtained from the toric line and the determinant. -/
lemma quotient_at_two :
    haveI : Fact P.p.Prime := ⟨P.pp⟩
    ∃ (π : P.freyCurve.AbsoluteTorsion P.p →ₗ[ZMod P.p] ZMod P.p)
      (_ : Function.Surjective π) (δ : GaloisRep ℚ_[2] (ZMod P.p) (ZMod P.p)),
      ∀ g : Γ₂, ∀ x, π (ρ₂ g x) = δ g (π x) ∧ I₂ ≤ δ.ker ∧ ∀ g : Γ₂, δ g * δ g = 1 := by
  letI : Fact P.p.Prime := ⟨P.pp⟩
  have hd (g : Γ₂) : LinearMap.det (ρ₂ g) = Node.chi P.p g :=
    cyclotomic_determinant P (Field.absoluteGaloisGroup.map (algebraMap ℚ ℚ_[2]) g)
  have hop : IsOpen ((ρ₂).ker : Set Γ₂) := by
    rw [GaloisRep.ker_map]
    exact (P.freyCurve.torsionGaloisActionHom_ker_isOpen P.p P.hppos).preimage
      (Field.absoluteGaloisGroup.map (algebraMap ℚ ℚ_[2])).continuous_toFun
  obtain ⟨e, he⟩ := torsion_comparison P ℚ_[2] (algebraMap ℚ ℚ_[2])
  obtain ⟨x,hx,hg⟩ := Node.toric_line P
  obtain ⟨y,rfl⟩ := e.surjective x
  have hy : y ≠ 0 := fun h ↦ hx (by rw [h,map_zero])
  obtain ⟨π,hπ,h⟩ := complement (torsion_rank P) y hy
  refine ⟨π,hπ,sign_character ρ₂ hop I₂ π hπ (fun g ↦ ?_)⟩
  obtain ⟨s,hs,hI,hsx⟩ := hg g
  refine ⟨s,hs,hI,h (ρ₂ g) s hs ?_ ?_⟩
  · erw [hd g]
    exact ((cyclotomicCharacter (AlgebraicClosure ℚ) P.p
      (Field.absoluteGaloisGroup.map (algebraMap ℚ ℚ_[2]) g).toRingEquiv).isUnit.map
        PadicInt.toZMod).ne_zero
  · apply e.injective
    erw [he g y,hsx,hd g]
    generalize ((s : ZMod P.p) * Node.chi P.p g) = a
    rw [← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    exact (map_nsmul e a.val y).symm

end Two

section Assembly

open scoped Classical

/-- At p the good reduction case needs the finite flat kernel of multiplication by p. -/
def GoodReductionModel : Prop :=
  haveI : Fact P.p.Prime := ⟨P.pp⟩
  let v := P.pp.toHeightOneSpectrumRingOfIntegersRat
  let E := P.freyCurve.map (algebraMap ℚ (v.adicCompletion ℚ))
  E.HasGoodReduction (v.adicCompletionIntegers ℚ) →
    HasLocalFlatModel v (E.galoisRep P.p P.hppos)

private lemma two_unit_at_p :
    IsUnit (2 : P.pp.toHeightOneSpectrumRingOfIntegersRat.adicCompletionIntegers ℚ) := by
  have hn : P.p ≠ 2 := by have := P.hp5; omega
  have h : IsUnit ((2 : ℤ) :
      P.pp.toHeightOneSpectrumRingOfIntegersRat.adicCompletionIntegers ℚ) := by
    apply (local_unit_iff P.pp _).mpr
    exact fun e ↦ hn ((Nat.prime_dvd_prime_iff_eq P.pp Nat.prime_two).mp (Int.ofNat_dvd.mp e))
  simpa using h

/-- The reciprocal chart supplies the good reduction model at p. -/
lemma good_reduction_model : GoodReductionModel P := by
  letI : Fact P.p.Prime := ⟨P.pp⟩
  let v := P.pp.toHeightOneSpectrumRingOfIntegersRat
  let K := v.adicCompletion ℚ
  let R := v.adicCompletionIntegers ℚ
  let E := P.freyCurve.map (algebraMap ℚ K)
  let W := P.freyCurveInt.map (Int.castRingHom R)
  haveI : Finite (E.AbsoluteTorsion P.p) :=
    (E.map (algebraMap _ (AlgebraicClosure K))).n_torsion_finite P.hppos
  intro h
  have hw : E = W.map (algebraMap R K) := model_eq P R K
  have hw' : E.map (algebraMap K (AlgebraicClosure K)) =
      W.map (algebraMap R (AlgebraicClosure K)) := by
    rw [hw, WeierstrassCurve.map_map, IsScalarTower.algebraMap_eq R K (AlgebraicClosure K)]
  have hd : IsUnit W.Δ := by
    have hv : valuation K (IsDiscreteValuationRing.maximalIdeal R) E.Δ = 1 := h.goodReduction
    rw [hw, WeierstrassCurve.map_Δ, valuation_eq_one_iff_notMem] at hv
    exact not_not.mp (fun h ↦ hv ((mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr h)))
  exact flat_of_coordinates v (E.galoisRep P.p P.hppos)
    (Reciprocal.good_coordinates E W hw' (map_one _) (map_zero _) (map_zero _)
      (two_unit_at_p P) hd P.hp_odd P.hppos)

lemma unramified_away
    (q : ℕ) (hq : q.Prime) (h : q ≠ 2 ∧ q ≠ P.p) :
    haveI : Fact P.p.Prime := ⟨P.pp⟩
    (P.freyCurve.galoisRep P.p P.hppos).IsUnramifiedAt
      hq.toHeightOneSpectrumRingOfIntegersRat := by
  letI : Fact P.p.Prime := ⟨P.pp⟩
  by_cases hb : (q : ℤ) ∣ P.a * P.b * P.c
  · let v := hq.toHeightOneSpectrumRingOfIntegersRat
    obtain ⟨e, he⟩ := comparison_at P v
    constructor
    intro g hg
    change (P.freyCurve.galoisRep P.p P.hppos).toLocal v g = 1
    apply LinearMap.ext
    intro x
    apply e.injective
    exact (he g x).trans (Components.bad_fixed P hq h.1 h.2 hb g hg (e x))
  · exact torsion_isUnramified_of_good P hq h.2 hb

lemma flat_at_p :
    haveI : Fact P.p.Prime := ⟨P.pp⟩
    (P.freyCurve.galoisRep P.p P.hppos).IsFlatAt P.pp.toHeightOneSpectrumRingOfIntegersRat := by
  letI : Fact P.p.Prime := ⟨P.pp⟩
  let v := P.pp.toHeightOneSpectrumRingOfIntegersRat
  apply flat_of_prolongation
  obtain ⟨e, he⟩ := comparison_at P v
  refine pull_model v e he ?_
  by_cases hb : (P.p : ℤ) ∣ P.a * P.b * P.c
  · have h2 : P.p ≠ 2 := by have := P.hp5; omega
    let K := v.adicCompletion ℚ
    let E := P.freyCurve.map (algebraMap ℚ K)
    haveI : Finite (E.AbsoluteTorsion P.p) :=
      (E.map (algebraMap _ (AlgebraicClosure K))).n_torsion_finite P.hppos
    exact flat_of_coordinates v (E.galoisRep P.p P.hppos)
      (Components.bad_coordinates P P.pp h2 hb)
  · exact good_reduction_model P (good_reduction P P.pp hb)

end Assembly

end FreyCurve

theorem FreyCurve.torsion_isHardlyRamified :
    haveI : Fact (P.p.Prime) := ⟨P.pp⟩
    IsHardlyRamified P.hp_odd (FreyCurve.torsion_rank P)
      (P.freyCurve.galoisRep P.p (show 0 < P.p from P.hppos)) :=
  by
    letI : Fact P.p.Prime := ⟨P.pp⟩
    exact ⟨FreyCurve.cyclotomic_determinant P, FreyCurve.unramified_away P,
      FreyCurve.flat_at_p P, FreyCurve.quotient_at_two P⟩

theorem FreyCurve.torsion_not_isIrreducible :
    haveI : Fact (P.p.Prime) := ⟨P.pp⟩
    ¬ GaloisRep.IsIrreducible (P.freyCurve.galoisRep P.p P.hppos) := by
  letI : Fact P.p.Prime := ⟨P.pp⟩
  exact FLT.B5Reduction.b5 P.hp5 P.hp_odd (FreyCurve.torsion_rank P)
    (FreyCurve.torsion_isHardlyRamified P)
