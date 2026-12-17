/-
Copyright (c) 2025 Kevin Buzzard. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Buzzard
-/
module

public import FLT.GaloisRepresentation.HardlyRamified.Defs

/-!
# Mod-3 hardly ramified representations

A mod-3 hardly ramified representation is shown to be an extension of
the trivial character by the mod-3 cyclotomic character.
-/

@[expose] public section

namespace GaloisRepresentation.IsHardlyRamified

local notation3 "Γ" K:max => Field.absoluteGaloisGroup K

universe u

namespace ModThree

/-!
Work in the field cut out by the representation itself. On the kernel of the
mod-three cyclotomic character its image is a 3-group (see
`residual_index_of_degree`). A fixed vector for this subgroup gives either
a determinant vector or a globally fixed vector. In the latter case,
specialisation at three and the exclusion of a tame sextic field determine
the extension class. The last section constructs the quotient in both cases.
-/

section
variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- The coefficient map kills exactly the maximal ideal, even without assuming it is local. -/
lemma coeff_ker (k : Type u) [Field k] [Finite k] [Algebra ℤ_[3] k] :
    RingHom.ker (algebraMap ℤ_[3] k) = Ideal.span {(3 : ℤ_[3])} := by
  have hn : RingHom.ker (algebraMap ℤ_[3] k) ≠ ⊥ := by
    intro he
    haveI := Finite.of_injective _ ((RingHom.injective_iff_ker_eq_bot _).mpr he)
    exact not_finite ℤ_[3]
  rw [IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime _).isMaximal hn),
    PadicInt.maximalIdeal_eq_span_p]
  norm_num

lemma char_three (k : Type u) [Field k] [Finite k] [Algebra ℤ_[3] k] : CharP k 3 := by
  apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr
  rw [← map_natCast (algebraMap ℤ_[3] k), ← RingHom.mem_ker, coeff_ker]
  simp

namespace Specialization

open TensorProduct

section
variable {O : Type*} [CommRing O] {A : Type*}

/-- A point of order dividing three congruent to the identity modulo three is trivial.
The identities are the expansions of (y - 1)² and y³ - 1 under convolution. -/
lemma rigid [IsDomain O] [IsNoetherianRing O] [CharZero O]
    (hn : ¬IsUnit (3 : O)) (d e : A → O) (hd : ∀ x, 3 ∣ d x)
    (he : ∀ x, ∃ S : Finset (A × A),
      e x = ∑ z ∈ S, d z.1 * d z.2 ∧
      -(3 * d x) = ∑ z ∈ S, (3 * d z.1 + e z.1) * d z.2) :
    ∀ x, d x = 0 := by
  have hall (n : ℕ) : ∀ x, 3 ^ n ∣ d x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he' (x) : 3 ^ n * 3 ∣ e x := by
        obtain ⟨S, hS, _⟩ := he x
        rw [hS]
        exact Finset.dvd_sum fun z _ => mul_dvd_mul (ih z.1) (hd z.2)
      intro x
      obtain ⟨S, _, hS⟩ := he x
      apply (mul_dvd_mul_iff_right (by norm_num : (3 : O) ≠ 0)).mp
      rw [pow_succ, mul_comm (d x), ← dvd_neg, hS]
      apply Finset.dvd_sum
      intro z _
      apply mul_dvd_mul _ (hd z.2)
      apply dvd_add _ (he' z.1)
      rw [mul_comm (3 : O)]
      exact mul_dvd_mul (ih z.1) dvd_rfl
  intro x
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {(3 : O)})
    (by rwa [Ne, Ideal.span_singleton_eq_top])]
  apply Ideal.mem_iInf.mpr
  intro n
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact hall n x

end

section
variable {O : Type} [CommRing O] {K L : Type} [Field K] [Field L] [Algebra O K] [Algebra K L]
  {A : Type} [CommRing A] [Bialgebra O A]

local notation "Pt" => (K ⊗[O] A →ₐ[K] L)

noncomputable def ev (p : Pt) (x : A) : L := p (1 ⊗ₜ[O] x)

lemma ev_prod (x : A) :
    ∃ S : Finset (A × A), ∀ p q : Pt, ev (p * q) x = ∑ z ∈ S, ev p z.1 * ev q z.2 := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (Bialgebra.comulAlgHom O A x)
  refine ⟨S, fun p q => ?_⟩
  change Algebra.TensorProduct.lift p q (fun _ _ => .all _ _)
    (Bialgebra.comulAlgHom K (K ⊗[O] A) (1 ⊗ₜ[O] x)) = _
  rw [Bialgebra.TensorProduct.comulAlgHom_def, AlgHom.comp_apply,
    Algebra.TensorProduct.map_tmul, map_one, hS, TensorProduct.tmul_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro z _
  change Algebra.TensorProduct.lift p q _
    (Algebra.TensorProduct.tensorTensorTensorComm O K O K K K A A
      ((1 ⊗ₜ[K] 1) ⊗ₜ[O] (z.1 ⊗ₜ[O] z.2))) = _
  rw [Algebra.TensorProduct.tensorTensorTensorComm_tmul, Algebra.TensorProduct.lift_tmul]
  rfl

variable [Algebra O L] [IsScalarTower O K L]

lemma ev_ident (p : Pt) (h : ∀ x, ev p x = ev (1 : Pt) x) : p = 1 := by
  apply Algebra.TensorProduct.ext'
  intro r x
  rw [show r ⊗ₜ[O] x = r • (1 ⊗ₜ[O] x) from by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
    map_smul, map_smul, show p (1 ⊗ₜ[O] x) = _ from h x]
  rfl

lemma ev_int [Module.Finite O A] (p : Pt) (x : A) : IsIntegral O (ev p x) := by
  let f : A →ₐ[O] L := (p.restrictScalars O).comp Algebra.TensorProduct.includeRight
  exact (Algebra.IsIntegral.isIntegral (R := O) x).map f
end

section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {R : ValuationSubring K}
  {A : Type} [CommRing A] [Bialgebra R A] [Module.Finite R A]

local notation "Pt" => (K ⊗[R] A →ₐ[K] L)
local notation "B" => IntegralClosure R L

noncomputable def valAt (p : Pt) (x : A) : B := ⟨ev p x, ev_int p x⟩

lemma val_prod (x : A) :
    ∃ S : Finset (A × A), ∀ p q : Pt, valAt (p * q) x = ∑ z ∈ S, valAt p z.1 * valAt q z.2 := by
  obtain ⟨S, hS⟩ := ev_prod (O := R) (K := K) (L := L) x
  refine ⟨S, fun p q => ?_⟩
  have inj : Function.Injective (algebraMap B L) := fun _ _ h => Subtype.ext h
  apply inj
  rw [map_sum]
  simp only [map_mul]
  exact hS p q

lemma val_smul (g : Gal(L/K)) (p : Pt) (x : A) :
    valAt (g • p) x = g • valAt p x := rfl

variable [IsGalois K L]

lemma descends (p : Pt) (hp : ∀ g : Gal(L/K), g • p = p) (x : A) :
    ∃ y : R, algebraMap R B y = valAt p x := by
  apply Algebra.IsInvariant.isInvariant (G := Gal(L/K))
  intro g
  rw [← val_smul, hp]

omit [CommRing A] in
lemma sum_sub {D : Type} [CommRing D] (S : Finset (A × A)) (f g : A × A → D) :
    ∑ z ∈ S, (f z - g z) = ∑ z ∈ S, f z - ∑ z ∈ S, g z := Finset.sum_sub_distrib f g

omit [IsGalois K L] in
lemma expansion_all (x : A) :
    ∃ S : Finset (A × A), ∀ p : Pt, p ^ 3 = 1 →
      let d := fun y => valAt p y - valAt (1 : Pt) y
      let e := fun y => valAt (p * p) y - valAt p y - d y
      e x = ∑ z ∈ S, d z.1 * d z.2 ∧
      -(3 * d x) = ∑ z ∈ S, (3 * d z.1 + e z.1) * d z.2 := by
  obtain ⟨S, hs⟩ := val_prod (R := R) (K := K) (L := L) x
  refine ⟨S, fun p hp => ?_⟩
  have h (q : Pt) :
      ∑ z ∈ S, (valAt q z.1 - valAt (1 : Pt) z.1) *
        (valAt p z.2 - valAt (1 : Pt) z.2) =
        valAt (q * p) x - valAt q x - (valAt p x - valAt (1 : Pt) x) := by
    simp only [sub_mul, mul_sub, sum_sub, ← hs, mul_one, one_mul]
    ring
  refine ⟨(h p).symm, ?_⟩
  dsimp only
  have hc : p * p * p = 1 := by rwa [← sq, ← pow_succ]
  calc
    _ = (valAt (p * p * p) x - valAt (p * p) x - (valAt p x - valAt (1 : Pt) x)) +
        (valAt (p * p) x - valAt p x - (valAt p x - valAt (1 : Pt) x)) := by
          rw [hc]
          ring
    _ = _ := by
      rw [← h (p * p), ← h p, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring

variable [IsLocalRing (IntegralClosure R L)]

omit [IsGalois K L] in
lemma inertia_reduction (g : Gal(L/K))
    (hg : g ∈ (IsLocalRing.maximalIdeal B).toAddSubgroup.inertia Gal(L/K))
    (p q : Pt) (x : A) :
    valAt ((g • p) * q) x - valAt (p * q) x ∈ IsLocalRing.maximalIdeal B := by
  obtain ⟨S, hs⟩ := val_prod (R := R) (K := K) (L := L) x
  rw [hs, hs, ← sum_sub]
  apply Ideal.sum_mem
  intro z _
  rw [← sub_mul, val_smul]
  exact Ideal.mul_mem_right _ _ (AddSubgroup.mem_inertia.mp hg _)

lemma trivial_of_reduces [IsNoetherianRing R] [CharZero R]
    (hm : IsLocalRing.maximalIdeal R = Ideal.span {(3 : R)})
    (p : Pt) (hp : p ^ 3 = 1) (hfix : ∀ g : Gal(L/K), g • p = p)
    (hred : ∀ x : A, valAt p x - valAt (1 : Pt) x ∈ IsLocalRing.maximalIdeal B) :
    p = 1 := by
  let j := algebraMap R B
  have hj : Function.Injective j := FaithfulSMul.algebraMap_injective R B
  choose u hu using descends p hfix
  choose v hv using descends (1 : Pt) (fun _ => smul_one _)
  choose w hw using descends (p * p) (fun g => by rw [smul_mul', hfix])
  let d (x : A) : R := u x - v x
  let e (x : A) : R := w x - u x - d x
  have hd (x : A) : 3 ∣ d x := by
    rw [← Ideal.mem_span_singleton, ← hm, ← IsLocalRing.maximalIdeal_comap j, Ideal.mem_comap]
    simpa only [j, d, map_sub, hu, hv] using hred x
  have hn : ¬IsUnit (3 : R) := by
    rw [← Ideal.span_singleton_eq_top, ← hm]
    exact Ideal.IsMaximal.ne_top inferInstance
  have hf : ∀ x, d x = 0 := by
    apply rigid hn d e hd
    intro x
    obtain ⟨S, hs⟩ := expansion_all (R := R) (K := K) (L := L) x
    obtain ⟨hS, hS'⟩ := hs p hp
    refine ⟨S, hj ?_, hj ?_⟩
    · simpa only [e, d, j, map_sub, map_sum, map_mul, hu, hv, hw] using hS
    · simpa only [e, d, j, map_sub, map_sum, map_mul, map_add, map_neg, map_ofNat, hu, hv,
        hw] using hS'
  apply ev_ident
  intro x
  have hh := congrArg j (sub_eq_zero.mp (show u x - v x = 0 from hf x))
  rw [show j (u x) = _ from hu x, show j (v x) = _ from hv x] at hh
  exact congrArg (algebraMap B L) hh

/-- Specialization kills inertia differences and is injective on rational
three-torsion. Here the identification of the points is only additive. -/
lemma diff_zero [IsNoetherianRing R] [CharZero R]
    (hm : IsLocalRing.maximalIdeal R = Ideal.span {(3 : R)})
    {M : Type*} [AddCommGroup M] [DistribMulAction Gal(L/K) M]
    (f : Additive (K ⊗[R] A →ₐ[K] L) →+[Gal(L/K)] M) (hf : Function.Bijective f)
    (h3 : ∀ x : M, x + x + x = 0) (g : Gal(L/K))
    (hg : g ∈ (IsLocalRing.maximalIdeal B).toAddSubgroup.inertia Gal(L/K))
    (x : M) (hx : ∀ σ : Gal(L/K), σ • (g • x - x) = g • x - x) : g • x - x = 0 := by
  let F (p : Pt) := f (Additive.ofMul p)
  have hF : Function.Injective F := hf.1.comp Additive.ofMul.injective
  have h1 : F 1 = 0 := map_zero f
  have hmul (p q : Pt) : F (p * q) = F p + F q := map_add f _ _
  have hact (σ : Gal(L/K)) (p : Pt) : F (σ • p) = σ • F p := map_smul f σ _
  have hc (p : Pt) : p ^ 3 = 1 := by
    apply hF
    rw [pow_succ, sq, hmul, hmul, h3, h1]
  obtain ⟨z, hz⟩ := hf.2 x
  let p := z.toMul
  have hp : F p = x := hz
  let q := (g • p) * (p * p)
  have hq : F q = g • x - x := by
    have hh : x + x = -x := eq_neg_of_add_eq_zero_left (h3 x)
    unfold q
    rw [hmul, hmul, hact, hp, hh, sub_eq_add_neg]
  have hfix (σ : Gal(L/K)) : σ • q = q := hF (by rw [hact, hq, hx])
  have hred (a : A) : valAt q a - valAt (1 : Pt) a ∈ IsLocalRing.maximalIdeal B := by
    have h := inertia_reduction g hg p (p * p) a
    rw [← mul_assoc p p p, ← sq, ← pow_succ, hc] at h
    simpa only [q, sq] using h
  rw [← hq, trivial_of_reduces hm q (hc q) hfix hred, h1]
end

end Specialization

open TensorProduct

lemma one_tmul_ne {x : V} (h : (1 : k ⧸ (⊥ : Ideal k)) ⊗ₜ[k] x = 0) : x = 0 := by
  let f := Ideal.Quotient.liftₐ (⊥ : Ideal k) (AlgHom.id k k) (by simp)
  have hh := congrArg (TensorProduct.map f.toLinearMap (LinearMap.id : V →ₗ[k] V)) h
  rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one, LinearMap.id_apply,
    map_zero] at hh
  simpa using congrArg (TensorProduct.lid k V) hh

end

local notation "Frob" => Field.AbsoluteGaloisGroup.adicArithFrob

section Frobenius

open IsLocalRing IsDedekindDomain
open scoped NumberField

/-- The reduction of a rational approximation determines an element of the prime field. -/
private lemma residueCard_of_dense_rat {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀] (f : ℚ →+* K)
    (hd : DenseRange f) {p : ℕ} (hp : p.Prime)
    (hc : CharP (ResidueField (Valued.v : Valuation K Γ₀).valuationSubring) p) :
    Nat.card (ResidueField (Valued.v : Valuation K Γ₀).valuationSubring) = p := by
  let O := (Valued.v : Valuation K Γ₀).valuationSubring
  letI : Fact p.Prime := ⟨hp⟩
  let i := ZMod.castHom (dvd_refl p) (ResidueField O)
  have hs : Function.Surjective i := by
    intro r
    obtain ⟨x, rfl⟩ := residue_surjective r
    have hn : {y : K | Valued.v (y - x.val) < 1} ∈ nhds x.val := by
      refine Valued.mem_nhds.mpr ⟨1, fun y hy ↦ ?_⟩
      exact Valued.v.restrict_lt_one_iff.mp hy
    obtain ⟨_, hq, q, rfl⟩ := mem_closure_iff_nhds.mp (hd x.val) _ hn
    have he : (q.num : ResidueField O) = residue O x * q.den := by
      rw [← map_intCast (residue O), ← map_natCast (residue O), ← map_mul,
        ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
      change Valued.v (O.subtype (↑q.num - x * ↑q.den)) < 1
      rw [map_sub, map_mul, map_intCast, map_natCast]
      have heq := congrArg f q.mul_den_eq_num
      rw [map_mul, map_natCast, map_intCast] at heq
      rw [← heq, ← sub_mul, map_mul]
      have hd' : Valued.v (q.den : K) ≤ 1 := by
        rw [← map_natCast O.subtype]
        exact (q.den : O).property
      exact (mul_le_of_le_one_right' hd').trans_lt hq
    have hcop : IsCoprime q.num (q.den : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced)
    have hne : (q.den : ResidueField O) ≠ 0 := by
      intro h
      obtain ⟨a, b, hab⟩ := hcop.map (Int.castRingHom (ResidueField O))
      simp [he, h] at hab
    exact ⟨(q.num : ZMod p) / q.den, by rw [map_div₀, map_intCast, map_natCast,
      div_eq_iff hne, he]⟩
  rw [← Nat.card_congr (Equiv.ofBijective i ⟨i.injective, hs⟩),
    Nat.card_eq_fintype_card, ZMod.card]

private lemma rat_residue_char {p : ℕ} (hp : p.Prime) :
    CharP (ResidueField (hp.toHeightOneSpectrumRingOfIntegersRat.adicCompletionIntegers ℚ)) p := by
  let v := hp.toHeightOneSpectrumRingOfIntegersRat
  let O := v.adicCompletionIntegers ℚ
  have h : (p : 𝓞 ℚ) ∈ v.asIdeal := by
    change Rat.ringOfIntegersEquiv (p : 𝓞 ℚ) ∈ Ideal.span {(p : ℤ)}
    rw [map_natCast]
    exact Ideal.subset_span (Set.mem_singleton _)
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  rw [← map_natCast (residue O), residue_eq_zero_iff,
    ← map_natCast (algebraMap (𝓞 ℚ) O)]
  apply (Valuation.mem_maximalIdeal_iff (v.adicCompletion ℚ) Valued.v).mpr
  exact (v.valuedAdicCompletion_eq_valuation (K := ℚ) (p : 𝓞 ℚ)).trans_lt
    ((v.valuation_lt_one_iff_mem (K := ℚ) _).mpr h)

private lemma rat_residue_card {p : ℕ} (hp : p.Prime) :
    Nat.card (ResidueField (hp.toHeightOneSpectrumRingOfIntegersRat.adicCompletionIntegers ℚ)) =
      p := by
  let v := hp.toHeightOneSpectrumRingOfIntegersRat
  exact residueCard_of_dense_rat _ (v.denseRange_algebraMap ℚ) hp (rat_residue_char hp)

private lemma enough_three_roots (n : ℕ) :
    HasEnoughRootsOfUnity (AlgebraicClosure ℚ) (3 ^ n) := by
  refine ⟨?_, rootsOfUnity.isCyclic _ _⟩
  cases n with
  | zero => exact ⟨1, by simp⟩
  | succ n =>
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : AlgebraicClosure ℚ)
      (show 0 < 2 by decide)
    let u := (s - 1) / 2
    have hu : u ^ 2 + u + 1 = 0 := by
      dsimp [u]
      linear_combination hs / 4
    have hne : u ≠ 1 := by
      intro h
      rw [h] at hu
      norm_num at hu
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq u (show 0 < 3 ^ n by positivity)
    refine ⟨ζ, IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime_pow (hζ.trans_ne hne) ?_)⟩
    rw [pow_succ, pow_mul, hζ]
    linear_combination (u - 1) * hu

/-- Arithmetic Frobenius on an integral closure acts on prime-to-residue-characteristic
roots of unity in the field itself by the cardinality of the base residue field. -/
private lemma frob_pow_of_unit {A L G : Type*} [CommRing A] [IsLocalRing A]
    [Field L] [Algebra A L] [IsLocalRing (IntegralClosure A L)]
    [Group G] [MulSemiringAction G L] [SMulCommClass G A L]
    {σ : G} (hσ : IsArithFrobAt A σ (maximalIdeal (IntegralClosure A L)))
    {n : ℕ} (hn : 0 < n) (hu : IsUnit (n : A)) {z : L} (hz : z ^ n = 1) :
    σ • z = z ^ Nat.card (ResidueField A) := by
  let B := IntegralClosure A L
  let w : B := ⟨z, IsIntegral.of_pow hn (by rw [hz]; exact isIntegral_one)⟩
  have hw : w ^ n = 1 := Subtype.ext (by
    change (algebraMap B L) (w ^ n) = (algebraMap B L) 1
    rw [map_pow, map_one]
    exact hz)
  have hu' : (n : B) ∉ maximalIdeal B := notMem_maximalIdeal.mpr (by
    simpa only [map_natCast] using hu.map (algebraMap A B))
  have hunder : (maximalIdeal B).under A = maximalIdeal A :=
    eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)
  have he := hσ.apply_of_pow_eq_one hw hu'
  rw [hunder] at he
  have e := congrArg (algebraMap B L) he
  rw [map_pow] at e
  exact e

private lemma cyclotomic_three_arith {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    let v := hp.toHeightOneSpectrumRingOfIntegersRat
    ∀ σ : Field.absoluteGaloisGroup (v.adicCompletion ℚ),
    IsArithFrobAt (v.adicCompletionIntegers ℚ) σ
      (maximalIdeal (IntegralClosure (v.adicCompletionIntegers ℚ)
        (AlgebraicClosure (v.adicCompletion ℚ)))) →
    let g := Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ)) σ
    (cyclotomicCharacter (AlgebraicClosure ℚ) 3 g.toRingEquiv).val = (p : ℤ_[3]) := by
  intro v σ hσ g
  let O := v.adicCompletionIntegers ℚ
  let i := algebraMap ℚ (v.adicCompletion ℚ)
  letI : CharP (ResidueField O) p := rat_residue_char hp
  letI : ∀ n : ℕ, HasEnoughRootsOfUnity (AlgebraicClosure ℚ) (3 ^ n) := enough_three_roots
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) (3 ^ n)
  have hu : IsUnit ((3 ^ n : ℕ) : O) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast, Ne, CharP.cast_eq_zero_iff _ p]
    exact fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow h))
  have hroot : g z = z ^ p := by
    apply (AlgebraicClosure.map i).injective
    rw [map_pow, Field.absoluteGaloisGroup.lift_map]
    have h := frob_pow_of_unit hσ
      (show 0 < 3 ^ n by positivity) hu
      (show (AlgebraicClosure.map i z) ^ 3 ^ n = 1 by rw [← map_pow, hz.pow_eq_one, map_one])
    rw [rat_residue_card hp] at h
    exact h
  apply ZMod.val_injective
  apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [← cyclotomicCharacter.spec 3 g.toRingEquiv z hz.pow_eq_one, map_natCast,
    ZMod.val_natCast]
  exact hroot.trans (pow_eq_pow_mod p hz.pow_eq_one)

/-- Evaluation on the specific arithmetic Frobenius used by `GaloisRep.toLocal`. -/
theorem cyclotomic_three_frob {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    let v := hp.toHeightOneSpectrumRingOfIntegersRat
    let g := Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ)) (Frob v)
    (cyclotomicCharacter (AlgebraicClosure ℚ) 3 g.toRingEquiv).val = (p : ℤ_[3]) := by
  exact cyclotomic_three_arith hp hp3 _ (Field.AbsoluteGaloisGroup.isArithFrobAt_adicArithFrob _)

end Frobenius

section Trace

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V]

/-- An invariant rank-one quotient determines the trace in rank two, even when the
coefficient ring has zero divisors. -/
theorem trace_mod_of_invariant_quotient (hV : Module.rank R V = 2) (A : Module.End R V)
    (J : Ideal R) (π : V →ₗ[R] R ⧸ J) (hs : Function.Surjective π) (hi : ∀ x, π (A x) = π x) :
    LinearMap.trace R V A - (1 + LinearMap.det A) ∈ J := by
  nontriviality R
  let b := Module.finBasisOfFinrankEq R V
    (show Module.finrank R V = 2 by
      apply Module.finrank_eq_of_rank_eq
      simpa using hV)
  let B : Module.End R V := 1 - A
  let C := (LinearMap.toMatrix b b).symm (LinearMap.toMatrix b b B).adjugate
  have h : B * C = LinearMap.det B • (1 : Module.End R V) := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_mul, map_smul, LinearMap.toMatrix_one]
    simp only [C, LinearEquiv.apply_symm_apply, Matrix.mul_adjugate, LinearMap.det_toMatrix]
  obtain ⟨x, hx⟩ := hs 1
  have hzero : LinearMap.det B ∈ J := by
    have e := congrArg (fun f : Module.End R V ↦ π (f x)) h
    change π (C x - A (C x)) = π (LinearMap.det B • x) at e
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    simpa only [map_sub, hi, sub_self, map_smul, hx, Algebra.smul_def, mul_one] using! e.symm
  rw [LinearMap.trace_eq_matrix_trace R b, ← LinearMap.det_toMatrix b, Matrix.trace_fin_two,
    Matrix.det_fin_two]
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two] at hzero
  simp [B, map_sub, LinearMap.toMatrix_one] at hzero
  convert J.neg_mem hzero using 1
  ring

end Trace

section Coefficients

open IsLocalRing

/-- Vanishing of locally constant right cocycles that vanish on S. -/
def ScalarVanishing {k : Type*} [Field k] (χ : (Γ ℚ) → k) (S : Set (Γ ℚ)) : Prop :=
  ∀ a : (Γ ℚ) → k, IsLocallyConstant a → (∀ g ∈ S, a g = 0) →
    (∀ g h, a (g * h) = a h + χ h * a g) → ∀ g, a g = 0

/-- The scalar equations need only be solved over the prime field. -/
private lemma scalarVanishing_map {k : Type*} [Field k] [Algebra (ZMod 3) k]
    {χ : (Γ ℚ) → ZMod 3} {S : Set (Γ ℚ)} (h : ScalarVanishing χ S) :
    ScalarVanishing (fun g ↦ algebraMap (ZMod 3) k (χ g)) S := by
  intro a hc hs hm g
  by_contra hn
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero (ZMod 3) hn
  apply hl
  refine h (l ∘ a) (hc.comp _) (fun u hu ↦ by simp [hs u hu]) ?_ g
  intro u v
  simp only [Function.comp_apply, hm, map_add, ← Algebra.smul_def, map_smul, smul_eq_mul]

end Coefficients

section SmallFields

/-- The mod-three cyclotomic character with values in the prime field. -/
noncomputable def cycloUnitsThree : (Γ ℚ) →* (ZMod 3)ˣ :=
  (Units.map PadicInt.toZMod.toMonoidHom).comp
    ((cyclotomicCharacter (AlgebraicClosure ℚ) 3).comp
      (MulSemiringAction.toRingAut (Γ ℚ) (AlgebraicClosure ℚ)))

noncomputable def cycloModThree (g : (Γ ℚ)) : ZMod 3 := cycloUnitsThree g

private lemma cyclo_neg (g : Γ ℚ) (hg : g ∉ cycloUnitsThree.ker) : cycloModThree g = -1 :=
  (show ∀ y : ZMod 3, y ≠ 0 → y ≠ 1 → y = -1 by decide)
    _ (Units.ne_zero _) (fun he ↦ hg (Units.ext he))

private lemma outside_product {g s : Γ ℚ} (h : g ∉ cycloUnitsThree.ker)
    (hs : s ∉ cycloUnitsThree.ker) : g * s ∈ cycloUnitsThree.ker := by
  rw [MonoidHom.mem_ker, map_mul, Units.ext_iff, Units.val_mul, Units.val_one]
  exact (show cycloModThree g * cycloModThree s = 1 by
    rw [cyclo_neg g h, cyclo_neg s hs, neg_mul_neg, one_mul])

/-- An inertia group transported to the global Galois group. -/
def inertiaImage {p : ℕ} (hp : p.Prime) : Set (Γ ℚ) :=
  let v := hp.toHeightOneSpectrumRingOfIntegersRat
  {g | ∃ σ ∈ localInertiaGroup v, Field.absoluteGaloisGroup.map
    (algebraMap ℚ (v.adicCompletion ℚ)) σ = g}

def oddInertia : Set (Γ ℚ) :=
  {g | ∃ (p : ℕ) (hp : p.Prime), p ≠ 2 ∧ g ∈ inertiaImage hp}

private lemma cyclo_fix_iff (g : (Γ ℚ)) {z : AlgebraicClosure ℚ} (hz : IsPrimitiveRoot z 3) :
    g ∈ cycloUnitsThree.ker ↔ g z = z := by
  letI : ∀ n : ℕ, HasEnoughRootsOfUnity (AlgebraicClosure ℚ) (3^n) := enough_three_roots
  let a := (cyclotomicCharacter (AlgebraicClosure ℚ) 3 g.toRingEquiv).val
  have h : g z = z ^ (PadicInt.toZModPow 1 a).val :=
    cyclotomicCharacter.spec 3 (n := 1) g.toRingEquiv z hz.pow_eq_one
  have eq : (PadicInt.toZModPow 1 a) = 1 ↔ PadicInt.toZMod a = 1 := by
    rw [← sub_eq_zero, ← map_one (PadicInt.toZModPow 1), ← map_sub, ← RingHom.mem_ker,
      PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero, map_one]
  change cycloUnitsThree g = 1 ↔ _
  rw [Units.ext_iff]
  change PadicInt.toZMod a = 1 ↔ _
  rw [← eq, h]
  constructor
  · intro he
    rw [he]
    exact pow_one z
  · intro he
    apply ZMod.val_injective
    apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    exact he.trans (pow_one z).symm

section Quadratic
open NumberField IsLocalRing TensorProduct
local notation "v₃" => Nat.prime_three.toHeightOneSpectrumRingOfIntegersRat
local notation "O" => IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v₃
local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v₃
local notation "C" => AlgebraicClosure K
local notation "B" => IntegralClosure O C
local notation "Δ" => Field.absoluteGaloisGroup K

private lemma three_uniformizer : maximalIdeal O = Ideal.span {(3 : O)} := by
  let v := v₃
  have hspan : v.asIdeal = Ideal.span {(3 : 𝓞 ℚ)} := by
    ext a
    change Rat.ringOfIntegersEquiv a ∈ Ideal.span {(3 : ℤ)} ↔ _
    rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, ← map_ofNat Rat.ringOfIntegersEquiv]
    constructor
    · intro h
      simpa only [RingEquiv.symm_apply_apply] using map_dvd Rat.ringOfIntegersEquiv.symm h
    · exact map_dvd Rat.ringOfIntegersEquiv
  have hval : Valued.v (algebraMap O K 3) = WithZero.exp (-1 : ℤ) := by
    rw [map_ofNat]
    have e := v.valuedAdicCompletion_eq_valuation («K» := ℚ) (3 : 𝓞 ℚ)
    refine Eq.trans ?_ (e.trans ((v.valuation_of_algebraMap _).trans ?_))
    · exact congrArg (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) (map_ofNat _ _).symm
    exact v.intValuation_singleton (by norm_num) hspan
  ext a
  have hi : (Valued.v : Valuation K (WithZero (Multiplicative ℤ))).Integers O :=
    Valuation.valuationSubring.integers _
  rw [Ideal.mem_span_singleton, hi.dvd_iff_le, hval,
    ← WithZero.lt_mul_exp_iff_le (by simp : WithZero.exp (-1 : ℤ) ≠ 0),
    ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  exact Valuation.mem_maximalIdeal_iff K Valued.v

private lemma descend_three (b : B) (hb : ∀ g : Δ, g • b = b) :
    b ∈ Set.range (algebraMap O B) := by
  have h : (algebraMap B C b) ∈ (⊥ : IntermediateField K C) := by
    rw [← IsGaloisGroup.fixedPoints_eq_bot Δ K C]
    exact fun g ↦ congrArg (algebraMap B C) (hb g)
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp h
  have hi : IsIntegral O a := by
    rw [← isIntegral_algebraMap_iff (algebraMap K C).injective, ha]
    exact b.property
  obtain ⟨r, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  refine ⟨r, ?_⟩
  rw [← IsScalarTower.algebraMap_apply O K C] at ha
  exact Subtype.ext ha

private lemma three_in_max : (3 : B) ∈ maximalIdeal B := by
  have hu : (maximalIdeal B).under O = maximalIdeal O :=
    eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)
  rw [← map_ofNat (algebraMap O B), ← Ideal.mem_under, hu, three_uniformizer]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- Each of the two ramified quadratic extensions has the original residue field.
Trace and the trace after multiplication by u suffice to see this. -/
private lemma quadratic_residue (u : B) (hu : u^2 = 3 ∨ u^2 = -3)
    (b : B) (hb : ∀ g : Δ, g • u = u → g • b = b) :
    ∃ a : O, residue B (algebraMap O B a) = residue B b := by
  let j := algebraMap O B
  have h3 : (3 : B) ≠ 0 := by
    rw [← map_ofNat j]
    exact (map_ne_zero_iff j (FaithfulSMul.algebraMap_injective O B)).mpr (by norm_num)
  have hne : u ≠ 0 := by
    rintro rfl
    rcases hu with h | h
    · exact h3 (by simpa using h.symm)
    · exact h3 (neg_eq_zero.mp (by simpa using h.symm))
  have hu' : u ∈ maximalIdeal B := by
    apply (inferInstance : (maximalIdeal B).IsPrime).mem_of_pow_mem 2
    rcases hu with h | h
    · rw [h]; exact three_in_max
    · rw [h]; exact neg_mem three_in_max
  by_cases he : ∀ g : Δ, g • u = u
  · obtain ⟨a, ha⟩ := descend_three b fun g ↦ hb g (he g)
    exact ⟨a, congrArg (residue B) ha⟩
  push Not at he
  obtain ⟨t, ht⟩ := he
  have sign (g : Δ) : g • u = u ∨ g • u = -u := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    have h : g • (3 : B) = 3 := by rw [← map_ofNat j, smul_algebraMap]
    rw [sq, ← smul_mul', ← sq]
    rcases hu with h' | h' <;> simp only [h', h, smul_neg]
  have htu := (sign t).resolve_left ht
  have pair (g : Δ) :
      g • (b + t • b) = b + t • b ∧ g • ((b - t • b) * u) = (b - t • b) * u := by
    have step (s : Δ) (hs : s • u = -u) : s • b = t • b := by
      apply (MulAction.injective t⁻¹)
      dsimp only
      rw [← mul_smul, inv_smul_smul]
      exact hb _ (by rw [mul_smul, hs, ← htu, inv_smul_smul])
    rw [smul_add, smul_mul', smul_sub, ← mul_smul]
    rcases sign g with h | h
    · rw [hb g h, step (g*t) (by rw [mul_smul, htu, smul_neg, h]), h]
      exact ⟨rfl, rfl⟩
    · rw [step g h, hb (g*t) (by rw [mul_smul, htu, smul_neg, h, neg_neg]), h]
      constructor <;> ring
  obtain ⟨a, ha⟩ := descend_three _ fun g ↦ (pair g).1
  obtain ⟨d, hd⟩ := descend_three _ fun g ↦ (pair g).2
  have hd' : d ∈ maximalIdeal O := by
    by_contra hn
    have hunit := (notMem_maximalIdeal.mp hn).map j
    rw [show j d = _ from hd] at hunit
    exact notMem_maximalIdeal.mpr hunit (Ideal.mul_mem_left _ _ hu')
  rw [three_uniformizer, Ideal.mem_span_singleton] at hd'
  obtain ⟨z, hz⟩ := hd'
  rw [hz, map_mul, map_ofNat] at hd
  have he : b - t • b ∈ maximalIdeal B := by
    rcases hu with h | h
    · have eq : b - t • b = u * j z := mul_right_cancel₀ hne (by
        rw [← hd, ← h]; change u ^ 2 * j z = _; ring)
      rw [eq]
      exact Ideal.mul_mem_right _ _ hu'
    · have eq : b - t • b = -(u * j z) := mul_right_cancel₀ hne (by
        rw [← hd, ← neg_eq_iff_eq_neg.mpr h]; change -(u ^ 2) * j z = _; ring)
      rw [eq]
      exact neg_mem (Ideal.mul_mem_right _ _ hu')
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero] at he
  refine ⟨a + a, ?_⟩
  rw [map_add, ha, map_add, map_add, ← he]
  have h : residue B 3 = 0 := (residue_eq_zero_iff _).mpr three_in_max
  rw [map_ofNat] at h
  linear_combination residue B b * h

set_option maxHeartbeats 800000 in
private lemma quadratic_frob (u : B) (hu : u^2 = 3 ∨ u^2 = -3) :
    ∃ g : Δ, g • u = u ∧ IsArithFrobAt O g (maximalIdeal B) := by
  let H := MulAction.stabilizer Δ u
  let D := FixedPoints.subalgebra O B H
  let Q := maximalIdeal B
  letI : CompactSpace H := isCompact_iff_compactSpace.mp
    (H.isClosed_of_isOpen (ContinuousSMulDiscrete.isOpen_stabilizer Δ u)).isCompact
  letI : ContinuousSMulDiscrete H B :=
    ⟨fun x y ↦ (ContinuousSMulDiscrete.isOpen_smul_eq Δ x y).preimage continuous_subtype_val⟩
  letI : Algebra.IsInvariant D B H := ⟨fun b hb ↦ ⟨⟨b, hb⟩, rfl⟩⟩
  let p := Q.under O
  let q := Q.under D
  let m := Ideal.quotientMap q (algebraMap O D) (show p ≤ q.comap (algebraMap O D) from le_rfl)
  have hbij : Function.Bijective m := by
    constructor
    · intro x y h
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk q (algebraMap O D x) = Ideal.Quotient.mk q (algebraMap O D y) at h
      rw [Ideal.Quotient.eq, ← map_sub] at h
      exact Ideal.Quotient.eq.mpr h
    · intro y
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, ha⟩ := quadratic_residue u hu y.val (fun g hg ↦ y.property (⟨g,hg⟩ : H))
      exact ⟨Ideal.Quotient.mk p a, Ideal.Quotient.eq.mpr
        ((residue_eq_zero_iff _).mp ((map_sub _ _ _).trans (sub_eq_zero.mpr ha)))⟩
  have hp : p = maximalIdeal O := eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)
  letI : Finite (O ⧸ p) := by rw [hp]; exact inferInstanceAs (Finite (ResidueField O))
  letI : Finite (D ⧸ q) := Finite.of_surjective m hbij.2
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant_of_profinite D H Q
  refine ⟨σ.val, σ.property, fun a ↦ ?_⟩
  change σ.val • a - a ^ Nat.card (O ⧸ p) ∈ Q
  rw [Nat.card_congr (Equiv.ofBijective m hbij)]
  exact hσ a

/-- Frobenius can be chosen to fix either square root, but it negates a
square root of -1. The ratio of the two lifts is the required inertia element. -/
private lemma inertia_moves_sqrt (u : B) (hu : u^2 = -3) :
    ∃ g ∈ localInertiaGroup v₃, g • u ≠ u := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : C) (show 0 < 2 by decide)
  let w : B := ⟨i, IsIntegral.of_pow (by decide : 0 < 2) (by
    rw [hi]; exact isIntegral_one.neg)⟩
  have hw : w^2 = -1 := by
    apply (show Function.Injective (algebraMap B C) from fun _ _ h ↦ Subtype.ext h)
    rw [map_pow, map_neg, map_one]
    exact hi
  obtain ⟨g, hg, hgf⟩ := quadratic_frob u (.inr hu)
  obtain ⟨t, ht, htf⟩ := quadratic_frob (w*u) (.inl (by rw [mul_pow, hw, hu]; ring))
  have hf : t • w = -w := by
    have h4 : w^4 = 1 := by rw [show 4 = 2*2 by rfl, pow_mul, hw]; ring
    have h4' : (4 : B) ∉ maximalIdeal B := by
      intro h
      exact notMem_maximalIdeal.mpr isUnit_one (by
        convert sub_mem h three_in_max using 1; ring)
    have h := htf.apply_of_pow_eq_one h4 h4'
    have hunder : (maximalIdeal B).under O = maximalIdeal O :=
      eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)
    rw [hunder, show Nat.card (O ⧸ maximalIdeal O) = 3 from rat_residue_card Nat.prime_three,
      pow_succ, hw, neg_one_mul] at h
    exact h
  refine ⟨t * g⁻¹, htf.mul_inv_mem_inertia hgf, fun he ↦ ?_⟩
  rw [mul_smul, inv_smul_eq_iff.mpr hg.symm] at he
  rw [smul_mul', hf, he, neg_mul] at ht
  have h2 : (2 : B) * (w*u) = 0 := by linear_combination -ht
  have h3 : (3 : B) ≠ 0 := by
    intro h
    have hh := congrArg (algebraMap B C) h
    rw [map_ofNat, map_zero] at hh
    norm_num at hh
  have h2' : (2 : B) ≠ 0 := by
    intro h
    have hh := congrArg (algebraMap B C) h
    rw [map_ofNat, map_zero] at hh
    norm_num at hh
  have hwu := congrArg (· ^ 2) ((mul_eq_zero.mp h2).resolve_left h2')
  rw [mul_pow, hw, hu, neg_mul_neg, one_mul, zero_pow (by decide)] at hwu
  exact h3 hwu

private lemma cyclo_nontrivial_inertia :
    ∃ s ∈ inertiaImage Nat.prime_three, s ∉ cycloUnitsThree.ker := by
  obtain ⟨z, hz⟩ := (enough_three_roots 1).1
  have hz' : IsPrimitiveRoot z 3 := hz
  let i := AlgebraicClosure.map (algebraMap ℚ K)
  let a := 2 * i z + 1
  have ha : a^2 = -3 := by
    have h := (hz'.map_of_injective i.injective).geom_sum_eq_zero (by decide)
    simp [Finset.sum_range_succ] at h
    dsimp only [a]
    linear_combination 4 * h
  let u : B := ⟨a, IsIntegral.of_pow (by decide : 0 < 2) (by
    rw [ha]; rw [← map_ofNat (algebraMap O C)]; exact (isIntegral_algebraMap).neg)⟩
  have hu : u^2 = -3 := by
    apply (show Function.Injective (algebraMap B C) from fun _ _ h ↦ Subtype.ext h)
    rw [map_pow, map_neg, map_ofNat]
    exact ha
  obtain ⟨g, hg, hne⟩ := inertia_moves_sqrt u hu
  let s := Field.absoluteGaloisGroup.map (algebraMap ℚ K) g
  refine ⟨s, ⟨g, hg, rfl⟩, fun hs ↦ hne (Subtype.ext ?_)⟩
  have h : g (i z) = i z := by
    rw [← Field.absoluteGaloisGroup.lift_map, (cyclo_fix_iff s hz').mp hs]
  change g (2 * i z + 1) = 2 * i z + 1
  rw [map_add, map_mul, map_ofNat, map_one, h]

end Quadratic

/-- The inertia in the explicit 2-adic model fixes a primitive cube root.
Its two conjugates have distinct reductions even in residue characteristic two. -/
private lemma explicit_two_cyclo (σ : Field.absoluteGaloisGroup ℚ_[2])
    (hσ : σ ∈ AddSubgroup.inertia
      ((IsLocalRing.maximalIdeal Z2bar).toAddSubgroup : AddSubgroup Z2bar)
      (Field.absoluteGaloisGroup ℚ_[2])) :
    Field.absoluteGaloisGroup.map (algebraMap ℚ ℚ_[2]) σ ∈ cycloUnitsThree.ker := by
  obtain ⟨z, hz⟩ := (enough_three_roots 1).1
  have hz' : IsPrimitiveRoot z 3 := hz
  let i := AlgebraicClosure.map (algebraMap ℚ ℚ_[2])
  have hi := hz'.map_of_injective i.injective
  rw [cyclo_fix_iff _ hz']
  apply i.injective
  rw [Field.absoluteGaloisGroup.lift_map]
  have hval : Valued.v (i z) ≤ 1 := by
    by_contra! h
    have := one_lt_pow₀ h (by decide : (3 : ℕ) ≠ 0)
    rw [← map_pow, hi.pow_eq_one, map_one] at this
    exact lt_irrefl _ this
  let w : Z2bar := ⟨i z, hval⟩
  have he : (2 : Z2bar) ∈ IsLocalRing.maximalIdeal Z2bar := by
    rw [Valuation.mem_maximalIdeal_iff]
    change spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (Z2bar.subtype 2) < 1
    rw [map_ofNat, ← map_ofNat (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])),
      spectralNorm_extends]
    have h := Padic.norm_p (p := 2)
    norm_num at h
    norm_num [h]
  have heq : σ (i z) = i z := by
    have h := hi.geom_sum_eq_zero (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, zero_add, pow_one] at h
    have h' := congrArg σ h
    simp only [map_add, map_pow, map_one, map_zero] at h'
    by_contra hn
    have hs : (σ (i z) - i z) * (σ (i z) + i z + 1) = 0 := by linear_combination h' - h
    have ha := (mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr hn)
    have hu : σ • w + w + 1 = 0 := by
      apply Z2bar.subtype_injective
      rw [map_add, map_add, map_one, map_zero]
      exact ha
    have hm : σ • w - w ∈ IsLocalRing.maximalIdeal Z2bar := hσ w
    have hmem : (1 : Z2bar) ∈ IsLocalRing.maximalIdeal Z2bar := by
      convert sub_mem (sub_mem (show σ • w + w + 1 ∈ IsLocalRing.maximalIdeal Z2bar by
        rw [hu]; exact zero_mem _) hm) (Ideal.mul_mem_right w _ he) using 1
      ring
    exact IsLocalRing.notMem_maximalIdeal.mpr isUnit_one hmem
  exact heq
private lemma cyclo_inertia {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (g : (Γ ℚ)) (hg : g ∈ inertiaImage hp) : cycloUnitsThree g = 1 := by
  let v := hp.toHeightOneSpectrumRingOfIntegersRat
  let i := Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ))
  obtain ⟨σ, hσ, rfl⟩ := hg
  have hf := Field.AbsoluteGaloisGroup.isArithFrobAt_adicArithFrob v
  have ha := cyclotomic_three_arith hp hp3 (σ * Frob v) (fun x ↦ by
    change (σ * Frob v) • x - _ ∈ _
    rw [mul_smul, ← sub_add_sub_cancel _ (Frob v • x) _]
    exact add_mem (hσ _) (hf x))
  have he : cycloUnitsThree (i (σ * Frob v)) = cycloUnitsThree (i (Frob v)) :=
    Units.ext (congrArg PadicInt.toZMod (ha.trans (cyclotomic_three_frob hp hp3).symm))
  rw [map_mul, map_mul] at he
  exact mul_right_cancel (he.trans (one_mul _).symm)

private lemma cyclo_kernel_open : IsOpen (cycloUnitsThree.ker : Set (Γ ℚ)) := by
  let χ (g : (Γ ℚ)) := (cyclotomicCharacter (AlgebraicClosure ℚ) 3 g.toRingEquiv).val
  have hc : Continuous χ := Units.continuous_val.comp
    (cyclotomicCharacter.continuous 3 ℚ (AlgebraicClosure ℚ))
  have he : (cycloUnitsThree.ker : Set (Γ ℚ)) = {g | ‖χ g - 1‖ < 1} := by
    ext g
    change cycloUnitsThree g = 1 ↔ ‖χ g - 1‖ < 1
    rw [Units.ext_iff, PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton,
      ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub,
      map_one, sub_eq_zero]
    rfl
  rw [he]
  exact isOpen_lt (hc.sub continuous_const).norm continuous_const

/-- The place at two in the definition uses the explicit 2-adic field.
For the degree argument only elements in the cyclotomic kernel are needed. -/
def twoInertiaOnKernel : Set (Γ ℚ) :=
  {g | g ∈ cycloUnitsThree.ker ∧ ∃ σ ∈
    AddSubgroup.inertia ((IsLocalRing.maximalIdeal Z2bar).toAddSubgroup : AddSubgroup Z2bar)
      (Field.absoluteGaloisGroup ℚ_[2]),
    Field.absoluteGaloisGroup.map (algebraMap ℚ ℚ_[2]) σ = g}

def FieldExclusions (H : Subgroup (Γ ℚ)) (d : ℕ) : Prop :=
  ((∀ (p : ℕ) (hp : p.Prime), ∀ g ∈ inertiaImage hp,
    g ^ (if p = 2 then 3 else if p = 3 then 2 else 1 : ℕ) ∈ H) → d ≠ 6) ∧
  ((∀ (p : ℕ) (hp : p.Prime), p ≠ 2 → p ≠ 3 → ∀ g ∈ inertiaImage hp, g ∈ H) →
    (∀ g ∈ twoInertiaOnKernel, g ^ 3 ∈ H) → 2 ∣ d → ¬3 ∣ d → d ≤ 2)

def SmallFieldBounds : Prop :=
  ∀ L : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ L → IsGalois ℚ L →
    FieldExclusions L.fixingSubgroup (Module.finrank ℚ L)

private lemma fixed_field_data (H : Subgroup (Γ ℚ)) (ho : IsOpen (H : Set (Γ ℚ))) (hn : H.Normal) :
    let L := IntermediateField.fixedField H
    FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ L.fixingSubgroup = H ∧
      H.index = Module.finrank ℚ L := by
  let L := IntermediateField.fixedField H
  let C : ClosedSubgroup (Γ ℚ) := ⟨H, H.isClosed_of_isOpen ho⟩
  have hfix : L.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField C
  obtain ⟨hfin, hgal⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).mp
    (by rw [hfix]; exact ⟨ho, hn⟩)
  have he : H.index = Module.finrank ℚ L := by
    calc
      _ = Nat.card (L →ₐ[ℚ] AlgebraicClosure ℚ) :=
        Nat.card_congr (InfiniteGalois.quotientEquivFixedFieldEmb ℚ (AlgebraicClosure ℚ) C)
      _ = _ := by rw [Nat.card_eq_fintype_card, AlgHom.card]
  exact ⟨hfin, hgal, hfix, he⟩

end SmallFields
/-! ### Discriminants from differences of conjugates -/

section Delta
open NumberField Matrix IsDedekindDomain
open scoped Classical
local notation "Fields" => IntermediateField ℚ (AlgebraicClosure ℚ)

section Interpolation

variable {A B ι : Type*} [CommRing A] [CommRing B] [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι ℤ A) (f : ι → A →+* B)

/-- Integral linear combinations of the columns of the embedding matrix include
all evaluations and are closed under multiplying by an evaluation minus a scalar. -/
private lemma integral_column (s : Finset ι) (x : ι → A) (c : ι → B) :
    ∃ v : ι → B, ∀ i, ∑ j, f i (b j) * v j = ∏ k ∈ s, (f i (x k) - c k) := by
  have aux (y : A) (i : ι) : ∑ j, f i (b j) * ((b.repr y j : ℤ) : B) = f i y := by
    conv_rhs => rw [← b.sum_repr y, map_sum]
    simp_rw [map_zsmul, zsmul_eq_mul, mul_comm]
  induction s using Finset.induction_on with
  | empty => exact ⟨fun j ↦ ↑(b.repr 1 j), fun i ↦ by rw [aux, map_one, Finset.prod_empty]⟩
  | @insert k s hk ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨fun j ↦ (∑ l, (b.repr (x k * b l) j : B) * v l) - c k * v j, fun i ↦ ?_⟩
    rw [Finset.prod_insert hk, ← hv, sub_mul, Finset.mul_sum, Finset.mul_sum]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, ← mul_assoc]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [← Finset.sum_mul, aux, map_mul]
    · exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma triangular_columns (r : ι → ι → Prop) [DecidableRel r] (x : ι → ι → A) :
    ∃ T : Matrix ι ι B, ∀ i j, (Matrix.of (fun u v ↦ f u (b v)) * T) i j =
      ∏ k, if r j k then (f i (x j k) - f k (x j k)) else 1 := by
  choose v hv using fun j ↦ integral_column b f (Finset.univ.filter (r j)) (x j)
    (fun k ↦ f k (x j k))
  refine ⟨Matrix.of fun u j ↦ v j u, fun i j ↦ ?_⟩
  rw [← Finset.prod_filter]
  exact hv j i

/-- Two opposite triangular interpolations account for every ordered pair once.
There is no monogeneity hypothesis, and a different test integer may be used
for each pair of embeddings. -/
private lemma square_det_dvd_pairs (x : ι → ι → A) :
    (Matrix.of (fun i j ↦ f i (b j))).det ^ 2 ∣
      ∏ i, ∏ j, if i = j then 1 else f i (x i j) - f j (x i j) := by
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let E := Matrix.of fun i j ↦ f i (b j)
  obtain ⟨T, hT⟩ := triangular_columns b f (· < ·) x
  obtain ⟨S, hS⟩ := triangular_columns b f (· > ·) x
  have ht : (E * T).BlockTriangular id := by
    intro i j hij
    rw [hT]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_pos (show j < i from hij), sub_self])
  have hs : (E * S).BlockTriangular OrderDual.toDual := by
    intro i j hij
    rw [hS]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_pos (show j > i from hij), sub_self])
  have hd : E.det ^ 2 ∣ (E*T).det * (E*S).det := by
    rw [det_mul, det_mul, sq, mul_mul_mul_comm]
    exact dvd_mul_right _ _
  rw [det_of_upperTriangular ht, det_of_lowerTriangular _ hs, ← Finset.prod_mul_distrib] at hd
  refine hd.trans (dvd_of_eq (Finset.prod_congr rfl fun i _ ↦ ?_))
  rw [hT, hS, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · subst j; simp
  · simp [h, h.ne', not_lt.mpr h.le]

private lemma embedding_trace [IsDomain B]
    (hne : (Matrix.of (fun i j ↦ f i (b j))).det ≠ 0) (x : A) :
    (Algebra.trace ℤ A x : B) = ∑ i, f i x := by
  let E := Matrix.of fun i j ↦ f i (b j)
  let N := (Int.castRingHom B).mapMatrix (Algebra.leftMulMatrix b x)
  let D := Matrix.diagonal fun i ↦ f i x
  have he : E * N = D * E := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    change ∑ l, f i (b l) * ((Algebra.leftMulMatrix b x l j : ℤ) : B) = f i x * f i (b j)
    rw [← map_mul]
    conv_rhs => rw [← b.sum_repr (x * b j), map_sum]
    simp_rw [Algebra.leftMulMatrix_eq_repr_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  have ht : (Algebra.trace ℤ A x : B) = N.trace := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace, Matrix.trace, Int.cast_sum]
    rfl
  rw [ht, ← trace_diagonal]
  apply mul_left_cancel₀ hne
  change E.det * N.trace = E.det * D.trace
  rw [← smul_eq_mul, ← smul_eq_mul E.det, ← trace_smul, ← trace_smul,
    ← Matrix.one_mul N, ← Matrix.one_mul D, ← Matrix.smul_mul, ← Matrix.smul_mul,
    ← Matrix.adjugate_mul, Matrix.mul_assoc, he, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
    Matrix.mul_adjugate, Matrix.adjugate_mul]

private lemma trace_matrix_det [IsDomain B]
    (hne : (Matrix.of (fun i j ↦ f i (b j))).det ≠ 0) :
    ((Algebra.traceMatrix ℤ b).det : B) = (Matrix.of (fun i j ↦ f i (b j))).det ^ 2 := by
  let E := Matrix.of fun i j ↦ f i (b j)
  have h : (Int.castRingHom B).mapMatrix (Algebra.traceMatrix ℤ b) = Eᵀ * E := by
    ext i j
    change ((Algebra.traceMatrix ℤ b i j : ℤ) : B) = _
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, embedding_trace b f hne, mul_apply]
    simp [E]
  change (Int.castRingHom B) (Algebra.traceMatrix ℤ b).det = E.det ^ 2
  rw [RingHom.map_det, h, det_mul, det_transpose, sq]
end Interpolation

section GaloisProducts
variable {A G ι : Type*} [CommRing A] [IsDomain A] [Group G] [Fintype G] [Fintype ι]
  [MulSemiringAction G A]

/-- The product at a single prime only requires one choice per nonidentity
automorphism. The other columns are obtained by translation. -/
private lemma disc_dvd_product (b : Module.Basis ι ℤ A) (e : ι ≃ G) (x : G → A)
    (h : ∀ g : G, g ≠ 1 → g • x g ≠ x g) :
    ((Algebra.traceMatrix ℤ b).det : A) ∣
      (∏ g : G, if g = 1 then 1 else g • x g - x g) ^ Fintype.card G := by
  let f : ι → A →+* A := fun i ↦ MulSemiringAction.toRingHom G A (e i)
  let y (i j : ι) := (e j)⁻¹ • x (e i * (e j)⁻¹)
  let z (g : G) := if g = 1 then (1 : A) else g • x g - x g
  have hi (i : ι) : (∏ j, if i = j then 1 else f i (y i j) - f j (y i j)) = ∏ g, z g := by
    let t := e.trans ((Equiv.inv G).trans (Equiv.mulLeft (e i)))
    refine Fintype.prod_equiv t _ _ fun j ↦ ?_
    change (if i = j then 1 else e i • y i j - e j • y i j) = z (e i * (e j)⁻¹)
    simp only [z, mul_inv_eq_one, EmbeddingLike.apply_eq_iff_eq, y, ← mul_smul]
    simp
  have hd := square_det_dvd_pairs b f y
  simp_rw [hi, Finset.prod_const, Finset.card_univ, Fintype.card_congr e] at hd
  have hn : (Matrix.of (fun i j ↦ f i (b j))).det ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0), zero_dvd_iff] at hd
    refine (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun g _ ↦ ?_)) hd
    by_cases hg : g = 1
    · simp [z, hg]
    simp [z, hg, sub_ne_zero.mpr (h g hg)]
  rw [trace_matrix_det b f hn]
  exact hd

end GaloisProducts

/-- Absolute discriminant, expanded here because the prescribed import
does not expose NumberField.discr. -/
noncomputable def absDisc (L : Fields) [FiniteDimensional ℚ L] : ℕ := by
  classical
  exact (Algebra.traceMatrix ℤ (RingOfIntegers.basis L)).det.natAbs

section Layers

variable {A G : Type*} [CommRing A] [IsDedekindDomain A] [Group G]
  [MulSemiringAction G A] (P : HeightOneSpectrum A)

private lemma exact_order {x : A} {n : ℕ} :
    P.intValuation x = WithZero.exp (-(n : ℤ)) ↔
      x ∈ P.asIdeal ^ n ∧ x ∉ P.asIdeal ^ (n+1) := by
  by_cases hx : x = 0
  · simp [hx, (WithZero.exp_pos (a := (n : ℤ))).ne]
  rw [← P.intValuation_le_pow_iff_mem, ← P.intValuation_le_pow_iff_mem,
    P.intValuation_eq_exp_neg_multiplicity hx, WithZero.exp_inj, WithZero.exp_le_exp,
    WithZero.exp_le_exp]
  omega

private lemma order_pow {x : A} {n : ℕ} (h : P.intValuation x = WithZero.exp (-(n : ℤ)))
    (m : ℕ) : P.intValuation (x ^ m) = WithZero.exp (-((m*n : ℕ) : ℤ)) := by
  rw [map_pow, h, ← WithZero.exp_nsmul, nsmul_eq_mul, Nat.cast_mul, mul_neg]

/-- Each successive quotient of powers of a Dedekind prime is generated by
any element of the corresponding exact order. -/
private lemma leading_coefficient {u : A} {n : ℕ}
    (hu : P.intValuation u = WithZero.exp (-(n : ℤ))) {x : A} (hx : x ∈ P.asIdeal ^ n) :
    ∃ a : A, x - a*u ∈ P.asIdeal ^ (n+1) := by
  obtain ⟨hu, hu'⟩ := (exact_order P).mp hu
  have he : Ideal.span {u} ⊔ P.asIdeal^(n+1) = P.asIdeal^n := by
    refine Ideal.eq_prime_pow_of_succ_lt_of_le P.ne_bot
      (lt_of_le_not_ge le_sup_right (fun h ↦ hu' ?_))
      (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hu) (Ideal.pow_le_pow_right (by omega)))
    exact h (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _)))
  rw [← he] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  exact ⟨a, by simpa using hz⟩

omit [IsDedekindDomain A] in
private lemma inertia_preserves {g : G} (hg : g ∈ P.asIdeal.inertia G)
    {n : ℕ} {x : A} (hx : x ∈ P.asIdeal ^ n) : g • x ∈ P.asIdeal ^ n := by
  let f := MulSemiringAction.toRingHom G A g
  have hp : P.asIdeal.map f ≤ P.asIdeal := by
    refine Ideal.map_le_iff_le_comap.mpr fun y hy ↦ ?_
    exact show g • y ∈ P.asIdeal by simpa using
      (add_mem (show g • y - y ∈ P.asIdeal from hg y) hy)
  have h := Ideal.mem_map_of_mem f hx
  rw [Ideal.map_pow] at h
  exact (show (P.asIdeal.map f)^n ≤ P.asIdeal^n from Ideal.pow_right_mono hp n) h

/-- Inertia acts on the nth graded piece by the nth power of its action on
the cotangent line. -/
private lemma action_layer {g : G} (hg : g ∈ P.asIdeal.inertia G) {t a : A}
    (ht : P.intValuation t = WithZero.exp (-1 : ℤ))
    (ha : g • t - a*t ∈ P.asIdeal^2) {n : ℕ} {x : A} (hx : x ∈ P.asIdeal^n) :
    g • x - a^n*x ∈ P.asIdeal^(n+1) := by
  have htn (k : ℕ) : P.intValuation (t^k) = WithZero.exp (-(k : ℤ)) := by
    simpa using order_pow P (n := 1) ht k
  have ht' : t ∈ P.asIdeal := by simpa using ((exact_order P).mp (htn 1)).1
  have hg' : g • t ∈ P.asIdeal := by
    simpa using inertia_preserves P hg (n := 1) (x := t) (by simpa using ht')
  have act (k : ℕ) : g • (t^k) - a^k * t^k ∈ P.asIdeal^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ t, smul_mul', pow_succ a]
      have h1 := Ideal.mul_mem_mul ih hg'
      have h2 := Ideal.mul_mem_mul (Ideal.mul_mem_left _ (a^k)
        ((exact_order P).mp (htn k)).1) ha
      rw [← pow_succ] at h1
      rw [← pow_add] at h2
      convert add_mem h1 h2 using 1
      ring
  obtain ⟨b, hb⟩ := leading_coefficient P (htn n) hx
  have h1 := inertia_preserves P hg hb
  rw [smul_sub, smul_mul'] at h1
  have h2 := Ideal.mul_mem_mul (show g • b - b ∈ P.asIdeal from hg b)
    ((exact_order P).mp (htn n)).1
  rw [← pow_succ'] at h2
  convert sub_mem (add_mem (add_mem h1 (Ideal.mul_mem_left _ (g • b) (act n)))
    (Ideal.mul_mem_left _ (a^n) h2)) (Ideal.mul_mem_left _ (a^n) hb) using 1
  ring

/-- The kernel of the action on the first layer has no nonidentity element
of order prime to the residue characteristic. -/
private lemma tame_faithful [FaithfulSMul G A] {g : G} (hg : g ∈ P.asIdeal.inertia G)
    {t : A} (ht : P.intValuation t = WithZero.exp (-1 : ℤ))
    (ha : g • t - t ∈ P.asIdeal^2)
    {m : ℕ} (hm : (m : A) ∉ P.asIdeal) (hpow : g^m = 1) : g = 1 := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α := A)
  intro x
  rw [one_smul, ← sub_eq_zero]
  by_contra hne
  let n := multiplicity P.asIdeal (Ideal.span {g • x - x})
  obtain ⟨hx, hx'⟩ := (exact_order P (n := n)).mp
    (P.intValuation_eq_exp_neg_multiplicity hne)
  have hfix (y : A) (hy : y ∈ P.asIdeal ^ n) : g • y - y ∈ P.asIdeal ^ (n+1) := by
    simpa using action_layer P hg ht (a := 1) (by simpa using ha) hy
  have aux (k : ℕ) : g^k • x - x - (k : A) * (g • x - x) ∈ P.asIdeal^(n+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hmem : g^k • x - x ∈ P.asIdeal ^ n := by
        simpa using add_mem (Ideal.pow_le_pow_right (Nat.le_succ n) ih)
          (Ideal.mul_mem_left _ (k : A) hx)
      have hh := hfix _ hmem
      rw [smul_sub] at hh
      rw [pow_succ' g, mul_smul, Nat.cast_succ]
      convert add_mem hh ih using 1
      ring
  specialize aux m
  rw [hpow, one_smul, sub_self, zero_sub, Ideal.neg_mem_iff] at aux
  exact hx' ((Ideal.IsPrime.mul_mem_pow _ aux).resolve_left hm)

private lemma layer_root {g : G} (hg : g ∈ P.asIdeal.inertia G) {t a : A}
    (ht : P.intValuation t = WithZero.exp (-1 : ℤ))
    (ha : g • t - a*t ∈ P.asIdeal^2) {m : ℕ} (hpow : g^m = 1) :
    Ideal.Quotient.mk P.asIdeal a ^ m = 1 := by
  have aux (k : ℕ) : g^k • t - a^k*t ∈ P.asIdeal^2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hj := inertia_preserves P hg ih
      rw [smul_sub, smul_mul'] at hj
      have h1 := Ideal.mul_mem_mul (show g • a^k - a^k ∈ P.asIdeal from hg _)
        (show t ∈ P.asIdeal by simpa using ((exact_order P (n := 1)).mp ht).1)
      rw [← sq] at h1
      rw [pow_succ' g, mul_smul, pow_succ a]
      convert add_mem (add_mem hj (Ideal.mul_mem_left _ (g • a^k) ha))
        (Ideal.mul_mem_left _ a h1) using 1
      ring
  have h := aux m
  rw [hpow, one_smul] at h
  rw [← map_pow, ← map_one (Ideal.Quotient.mk P.asIdeal), Ideal.Quotient.eq]
  apply (Ideal.IsPrime.mul_mem_pow P.asIdeal (b := t) (n := 2) _).resolve_right
    ((exact_order P (n := 1)).mp ht).2
  convert neg_mem h using 1
  ring

private lemma layer_inj [FaithfulSMul G A] {m : ℕ} (hm : (m : A) ∉ P.asIdeal)
    (hpow : ∀ g ∈ P.asIdeal.inertia G, g^m = 1) {t : A}
    (ht : P.intValuation t = WithZero.exp (-1 : ℤ))
    (g h : P.asIdeal.inertia G) (he : g.val • t - h.val • t ∈ P.asIdeal^2) : g = h := by
  apply Subtype.ext
  exact inv_mul_eq_one.mp (tame_faithful P
    (Subgroup.mul_mem _ (Subgroup.inv_mem _ h.property) g.property) ht (by
      have ht' := inertia_preserves P (Subgroup.inv_mem _ h.property) he
      rwa [smul_sub, inv_smul_smul, ← mul_smul] at ht') hm (hpow _ (h⁻¹*g).property)) |>.symm

private lemma roots_bound {R I : Type*} [CommRing R] [IsDomain R] [Finite I]
    (f : I → R) (hinj : Function.Injective f) {n : ℕ} (hn : 0 < n)
    (hf : ∀ i, f i ^ n = 1) : Nat.card I ≤ n := by
  letI := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.card_image_of_injective _ hinj,
    ← Polynomial.natDegree_X_pow_sub_C (r := (1 : R)) (n := n)]
  apply Polynomial.card_le_degree_of_subset_roots
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show x ∈ Finset.univ.image f from hx)
  rw [Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hn _), Polynomial.IsRoot]
  simp [hf]

private lemma tame_count [FaithfulSMul G A] [Finite G] {m p e : ℕ} (hm : (m : A) ∉ P.asIdeal)
    (hpow : ∀ g ∈ P.asIdeal.inertia G, g^m = 1)
    (he : P.intValuation (p : A) = WithZero.exp (-(e : ℤ))) (he0 : 0 < e) :
    Nat.card (P.asIdeal.inertia G) ≤ m ∧ Nat.card (P.asIdeal.inertia G) ≤ e := by
  let I := P.asIdeal.inertia G
  obtain ⟨t, ht⟩ := P.intValuation_exists_uniformizer
  have ht' := ((exact_order P (n := 1)).mp ht).1
  choose a ha using fun g : I ↦ leading_coefficient P (n := 1) ht
    (inertia_preserves P g.property ht')
  let f (g : I) := Ideal.Quotient.mk P.asIdeal (a g)
  have hi : Function.Injective f := by
    intro g h hh
    have hu := Ideal.mul_mem_mul (Ideal.Quotient.eq.mp hh)
      (show t ∈ P.asIdeal by simpa using ht')
    rw [← sq] at hu
    apply layer_inj P hm hpow ht
    convert add_mem (sub_mem (ha g) (ha h)) hu using 1
    ring
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  refine ⟨roots_bound f hi hm0 (fun g ↦ layer_root P g.property ht (ha g) (hpow _ g.property)),
    roots_bound f hi he0 (fun g ↦ ?_)⟩
  obtain ⟨hp, hp'⟩ := (exact_order P).mp he
  have h := action_layer P g.property ht (ha g) hp
  have hfix : g.val • (p : A) = (p : A) :=
    map_natCast (MulSemiringAction.toRingHom G A g.val) _
  rw [hfix] at h
  dsimp only [f]
  rw [← map_pow, ← map_one (Ideal.Quotient.mk P.asIdeal), Ideal.Quotient.eq]
  apply (Ideal.IsPrime.mul_mem_pow P.asIdeal (b := (p : A)) (n := e+1) _).resolve_right hp'
  convert neg_mem h using 1
  ring

omit [IsDedekindDomain A] in
private lemma inertia_size [Fintype G] :
    (Finset.univ.filter fun g : G ↦ g ≠ 1 ∧ g ∈ P.asIdeal.inertia G).card =
      Nat.card (P.asIdeal.inertia G) - 1 := by
  let I := P.asIdeal.inertia G
  have he : (Finset.univ.filter fun g : G ↦ g ≠ 1 ∧ g ∈ I) =
      (Finset.univ.filter fun g : G ↦ g ∈ I).erase 1 := by ext; simp
  have hi : Nat.card I = (Finset.univ.filter fun g : G ↦ g ∈ I).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype (fun g : G ↦ g ∈ I)
  rw [he, Finset.card_erase_of_mem (by simp), hi]

/-- At a tame prime a uniformizer separates every nonidentity element of
inertia to exact order one. For the other elements use a residue witness. -/
private lemma tame_tests [FaithfulSMul G A] [Fintype G] {m : ℕ} (hm : (m : A) ∉ P.asIdeal)
    (hpow : ∀ g ∈ P.asIdeal.inertia G, g^m = 1) :
    ∃ x : G → A, P.intValuation (∏ g : G, if g = 1 then 1 else g • x g - x g) =
      WithZero.exp (-((Nat.card (P.asIdeal.inertia G) - 1 : ℕ) : ℤ)) := by
  obtain ⟨t, ht⟩ := P.intValuation_exists_uniformizer
  have aux (g : G) : ∃ x : A, P.intValuation (if g = 1 then 1 else g • x - x) =
      if g ≠ 1 ∧ g ∈ P.asIdeal.inertia G then WithZero.exp (-1 : ℤ) else 1 := by
    by_cases hg : g = 1
    · exact ⟨0, by simp [hg]⟩
    by_cases hi : g ∈ P.asIdeal.inertia G
    · refine ⟨t, ?_⟩
      rw [if_neg hg, if_pos ⟨hg, hi⟩]
      exact (exact_order P (n := 1)).mpr ⟨by rw [pow_one]; exact hi t,
        fun h ↦ hg (tame_faithful P hi ht h hm (hpow _ hi))⟩
    change ¬∀ x : A, g • x - x ∈ P.asIdeal at hi
    obtain ⟨x, hx⟩ := not_forall.mp hi
    refine ⟨x, ?_⟩
    rw [if_neg hg, if_neg (fun h ↦ hi h.2), HeightOneSpectrum.intValuation_eq_one_iff]
    exact hx
  choose x hx using aux
  refine ⟨x, ?_⟩
  rw [map_prod]
  simp_rw [hx]
  rw [← Finset.prod_filter, Finset.prod_const, inertia_size, ← WithZero.exp_nsmul,
    nsmul_eq_mul, mul_neg, mul_one]
end Layers

section PrimeBounds
variable (L : Fields) [FiniteDimensional ℚ L] [IsGalois ℚ L]
local notation "G" => (L ≃ₐ[ℚ] L)

omit [IsGalois ℚ L] in
private lemma integers_faithful : FaithfulSMul G (𝓞 L) := by
  constructor
  intro g h he
  have he' (a : 𝓞 L) : g (algebraMap (𝓞 L) L a) = h (algebraMap (𝓞 L) L a) :=
    congrArg (algebraMap (𝓞 L) L) (he a)
  ext x
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 L) x
  rw [map_div₀, map_div₀, he', he']

/-- Only an upper bound for a sum of local orders is needed. Neither the
equality for the different nor the norm formula for the different is used. -/
private lemma local_to_disc (P : HeightOneSpectrum (𝓞 L)) {p e c : ℕ}
    (hp : p.Prime) (he : P.intValuation (p : 𝓞 L) = WithZero.exp (-(e : ℤ)))
    (x : G → 𝓞 L) (hc : P.intValuation (∏ g : G, if g = 1 then 1 else g • x g - x g) =
      WithZero.exp (-(c : ℤ))) :
    e * (absDisc L).factorization p ≤ c * Module.finrank ℚ L := by
  let b := RingOfIntegers.basis L
  have hcard : Fintype.card G = Module.finrank ℚ L := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  let t : Module.Free.ChooseBasisIndex ℤ (𝓞 L) ≃ G :=
    Fintype.equivOfCardEq ((Module.finrank_eq_card_basis (integralBasis L)).symm.trans hcard.symm)
  have hne (g : G) (hg : g ≠ 1) : g • x g ≠ x g := by
    intro hx
    rw [Finset.prod_eq_zero (Finset.mem_univ g) (by rw [if_neg hg, hx, sub_self]), map_zero] at hc
    exact WithZero.exp_pos.ne hc
  have hdvd := disc_dvd_product b t x hne
  let D := (Algebra.traceMatrix ℤ b).det
  let n := (absDisc L).factorization p
  have hd : p^n ∣ absDisc L := by
    by_cases hz : absDisc L = 0
    · rw [hz]; exact dvd_zero _
    exact (hp.pow_dvd_iff_le_factorization hz).mpr le_rfl
  have hi : ((p^n : ℕ) : ℤ) ∣ D := Int.natCast_dvd.mpr hd
  have ha := map_dvd (Int.castRingHom (𝓞 L)) hi
  change (((p^n : ℕ) : ℤ) : 𝓞 L) ∣ (D : 𝓞 L) at ha
  rw [Int.cast_natCast, Nat.cast_pow] at ha
  obtain ⟨y, hy⟩ := ha.trans hdvd
  have hv := order_pow P hc (Fintype.card G)
  rw [hy, map_mul, order_pow P he] at hv
  have hu := (le_of_eq hv.symm).trans (mul_le_of_le_one_right' (P.intValuation_le_one y))
  rw [WithZero.exp_le_exp, neg_le_neg_iff, Int.ofNat_le, hcard, mul_comm _ c, mul_comm n] at hu
  exact hu

omit [IsGalois ℚ L] in
private lemma order_at_prime (P : HeightOneSpectrum (𝓞 L)) {p : ℕ}
    (hp : p.Prime) (hpP : (p : 𝓞 L) ∈ P.asIdeal) :
    ∃ e : ℕ, 0 < e ∧ P.intValuation (p : 𝓞 L) = WithZero.exp (-(e : ℤ)) := by
  have hv := P.intValuation_eq_exp_neg_multiplicity
    (Nat.cast_ne_zero.mpr hp.ne_zero : (p : 𝓞 L) ≠ 0)
  refine ⟨_, Nat.pos_of_ne_zero (fun h ↦ ?_), hv⟩
  rw [h, Nat.cast_zero, neg_zero, WithZero.exp_zero] at hv
  exact HeightOneSpectrum.intValuation_eq_one_iff.mp hv hpP

private lemma tame_at_prime (P : HeightOneSpectrum (𝓞 L)) {p m : ℕ} (hp : p.Prime)
    (hpP : (p : 𝓞 L) ∈ P.asIdeal) (hm : ¬p ∣ m)
    (ht : ∀ g ∈ P.asIdeal.inertia G, g^m = 1) :
    m * (absDisc L).factorization p ≤ (m-1) * Module.finrank ℚ L := by
  letI := integers_faithful L
  have hchar : CharP (𝓞 L ⧸ P.asIdeal) p := (CharP.charP_iff_prime_eq_zero hp).mpr
    (by rw [← map_natCast (Ideal.Quotient.mk P.asIdeal), Ideal.Quotient.eq_zero_iff_mem]; exact hpP)
  have hm' : (m : 𝓞 L) ∉ P.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero_iff _ p]
    exact hm
  obtain ⟨e, he0, he⟩ := order_at_prime L P hp hpP
  obtain ⟨hle, hle'⟩ := tame_count P hm' ht he he0
  obtain ⟨x, hx⟩ := tame_tests P hm' ht
  have h := local_to_disc L P hp he x hx
  let r := Nat.card (P.asIdeal.inertia G)
  have hr : 0 < r := Nat.card_pos
  apply Nat.le_of_mul_le_mul_left _ he0
  rw [mul_left_comm e, ← mul_assoc e]
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ r * (m-1) := by
      change m*(r-1) ≤ _
      change r ≤ m at hle
      nlinarith [Nat.sub_add_cancel hr, Nat.sub_add_cancel (hr.trans_le hle)]
    _ ≤ _ := Nat.mul_le_mul_right _ hle'
end PrimeBounds
end Delta

section Digits
open IsDedekindDomain Polynomial
open scoped Classical

variable {A G : Type*} [CommRing A] [IsDedekindDomain A] [Group G]
  [MulSemiringAction G A] (P : HeightOneSpectrum A) (hp : (3 : A) ∈ P.asIdeal)
  [Finite (A ⧸ P.asIdeal)]

include hp in
private lemma lift_digit (a : A) (n : ℕ) :
    ∃ b : A, b - a ∈ P.asIdeal ∧ ∀ g ∈ P.asIdeal.inertia G, g • b - b ∈ P.asIdeal^(n+1) := by
  letI : Fintype (A ⧸ P.asIdeal) := Fintype.ofFinite _
  letI := Ideal.Quotient.field P.asIdeal
  have hchar : CharP (A ⧸ P.asIdeal) 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr
    (by rw [← map_natCast (Ideal.Quotient.mk P.asIdeal), Ideal.Quotient.eq_zero_iff_mem]; exact hp)
  have hh (y : A) : ∃ c : A, c^3-y ∈ P.asIdeal := by
    obtain ⟨z, hz⟩ := (Finite.injective_iff_surjective.mp
      (show Function.Injective (fun t : A ⧸ P.asIdeal ↦ t^3) from
        fun x y h ↦ sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 3) (by
          rw [sub_pow_char, sub_eq_zero]; exact h)))) (Ideal.Quotient.mk P.asIdeal y)
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨c, Ideal.Quotient.eq.mp (by rw [map_pow]; exact hz)⟩
  induction n generalizing a with
  | zero => exact ⟨a, by simp, fun g hg ↦ by rw [zero_add, pow_one]; exact hg a⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := hh a
    obtain ⟨b, hb, hg⟩ := ih c
    refine ⟨b^3, ?_, fun g h ↦ ?_⟩
    · rw [← Ideal.Quotient.eq, map_pow, Ideal.Quotient.eq.mpr hb, ← map_pow]
      exact Ideal.Quotient.eq.mpr hc
    have hm : g • b * g • b + g • b * b + b*b ∈ P.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_add, map_mul, map_mul, map_mul,
        Ideal.Quotient.eq.mpr (show g • b - b ∈ P.asIdeal from h b)]
      have h3 := CharP.cast_eq_zero (A ⧸ P.asIdeal) 3
      norm_num at h3
      linear_combination (Ideal.Quotient.mk P.asIdeal b)^2 * h3
    have hmul := Ideal.mul_mem_mul (hg g h) hm
    rw [← pow_succ] at hmul
    rw [show g • b^3 = (g • b)^3 from map_pow (MulSemiringAction.toRingHom G A g) _ _]
    convert hmul using 1
    ring

include hp in
private lemma expand_integer {t : A} (ht : P.intValuation t = WithZero.exp (-1 : ℤ))
    (a : A) (n : ℕ) :
    ∃ f : A[X], ∀ g ∈ P.asIdeal.inertia G, g • a - f.eval (g • t) ∈ P.asIdeal^n := by
  have aux (k : ℕ) (hk : k ≤ n) : ∃ f : A[X], ∃ y ∈ P.asIdeal^k, ∀ g ∈ P.asIdeal.inertia G,
      g • a - f.eval (g • t) - g • y ∈ P.asIdeal^n := by
    induction k with
    | zero => exact ⟨0, a, by simp, fun _ _ ↦ by simp⟩
    | succ k ih =>
      obtain ⟨f, y, hy, hf⟩ := ih (by omega)
      have ht' : P.intValuation (t^k) = WithZero.exp (-(k : ℤ)) := by
        simpa using order_pow P (n := 1) ht k
      obtain ⟨c, hc⟩ := leading_coefficient P ht' hy
      obtain ⟨b, hb, hb'⟩ := lift_digit (G := G) P hp c n
      have h1 := Ideal.mul_mem_mul hb ((exact_order P).mp ht').1
      rw [← pow_succ'] at h1
      refine ⟨f + C b * X^k, y - b*t^k, ?_, fun g hg ↦ ?_⟩
      · convert sub_mem hc h1 using 1
        ring
      rw [eval_add, eval_mul, eval_C, eval_pow, eval_X, smul_sub, smul_mul',
        show g • t^k = (g • t)^k from map_pow (MulSemiringAction.toRingHom G A g) _ _]
      convert add_mem (hf g hg) (Ideal.mul_mem_right ((g • t)^k) _
        (Ideal.pow_le_pow_right (Nat.le_succ n) (hb' g hg))) using 1
      ring
  obtain ⟨f,y,hy,hf⟩ := aux n le_rfl
  exact ⟨f, fun g hg ↦ by simpa using add_mem (hf g hg) (inertia_preserves P hg hy)⟩

include hp in
private lemma separates_inertia [FaithfulSMul G A] {t : A}
    (ht : P.intValuation t = WithZero.exp (-1 : ℤ)) :
    Function.Injective (fun g : P.asIdeal.inertia G ↦ g.val • t) := by
  intro g h he
  apply Subtype.ext
  apply FaithfulSMul.eq_of_smul_eq_smul (α := A)
  intro a
  by_contra hne
  obtain ⟨_, hx⟩ := (exact_order P).mp
    (P.intValuation_eq_exp_neg_multiplicity (sub_ne_zero.mpr hne))
  obtain ⟨f, hf⟩ := expand_integer (G := G) P hp ht a
    (multiplicity P.asIdeal (Ideal.span {g.val • a - h.val • a}) + 1)
  have hh := hf g.val g.property
  rw [show g.val • t = h.val • t from he] at hh
  exact hx (by simpa using sub_mem hh (hf h.val h.property))
end Digits

section Transfer
open NumberField IsDedekindDomain IsLocalRing Polynomial
open scoped Classical
local notation "Fields" => IntermediateField ℚ (AlgebraicClosure ℚ)
variable {L : Fields} [FiniteDimensional ℚ L] (P : HeightOneSpectrum (𝓞 L))
    {B : Type} [CommRing B] [IsLocalRing B] (F : 𝓞 L →+* B)
    (hP : ∀ a, a ∈ P.asIdeal ↔ residue B (F a) = 0)

include hP in
private lemma transfer_div {x y : 𝓞 L} (hx : x ≠ 0)
    (hy : P.intValuation y ≤ P.intValuation x) : F x ∣ F y := by
  have hx' : (x : L) ≠ 0 := by
    intro h; exact hx (RingOfIntegers.ext h)
  have hv : P.valuation L ((y : L) / x) ≤ 1 := by
    rw [map_div₀, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
      div_le_one₀ (lt_of_le_of_ne zero_le (P.intValuation_ne_zero _ hx).symm)]
    exact hy
  obtain ⟨n,d,he⟩ := P.exists_primeCompl_mul_eq_of_integer _ hv
  have he' : y*d.val = x*n := by
    apply RingOfIntegers.ext
    rw [div_mul_eq_mul_div, div_eq_iff hx'] at he
    simpa [RingOfIntegers.coe_eq_algebraMap, mul_comm] using he
  have hu := (residue_ne_zero_iff_isUnit _).mp (mt (hP d).mpr d.property)
  rw [← hu.dvd_mul_right, ← map_mul, he', map_mul]
  exact dvd_mul_right _ _

omit [FiniteDimensional ℚ L] [IsLocalRing B] in
private lemma interpolate_exact {ι : Type} [Fintype ι] (x : ι → 𝓞 L)
    (hi : Function.Injective x) (y : ι → B)
    (h : ∀ z : 𝓞 L, z ≠ 0 → ∃ f : B[X], ∀ i, F z ∣ y i - f.eval (F (x i))) :
    ∃ f : B[X], ∀ i, f.eval (F (x i)) = y i := by
  let s (i : ι) := Finset.univ.erase i
  let d (i : ι) := ∏ k ∈ s i, (x i - x k)
  have hd : ∏ i, d i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr (hi.ne (Finset.mem_erase.mp hk).1.symm)
  obtain ⟨f,hf⟩ := h _ hd
  have hdiv (i : ι) : F (d i) ∣ y i - f.eval (F (x i)) :=
    dvd_trans (map_dvd F (Finset.dvd_prod_of_mem d (Finset.mem_univ i))) (hf i)
  choose c hc using hdiv
  let q (i : ι) : B[X] := ∏ k ∈ s i, (X - C (F (x k)))
  refine ⟨f + ∑ i, q i * C (c i), fun i ↦ ?_⟩
  rw [eval_add, eval_finsetSum, Finset.sum_eq_single i, eval_mul, eval_C]
  · have he : (q i).eval (F (x i)) = F (d i) := by simp [q, d, eval_prod, map_prod]
    rw [he, ← hc, add_sub_cancel]
  · intro k _ hk
    rw [eval_mul]
    have hq : (q k).eval (F (x i)) = 0 := by
      unfold q; rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ i⟩)
        (by rw [eval_sub, eval_X, eval_C, sub_self])
    rw [hq, zero_mul]
  · simp

local notation "G" => (L ≃ₐ[ℚ] L)
local notation "I" => P.asIdeal.inertia G

include hP in

private lemma interpolate_integral [FaithfulSMul G (𝓞 L)] (hp : (3 : 𝓞 L) ∈ P.asIdeal)
    {t : 𝓞 L} (ht : P.intValuation t = WithZero.exp (-1 : ℤ))
    (y : I → B)
    (hy : ∀ n : ℕ, ∃ a : 𝓞 L, ∀ i : I, (3 : B)^n ∣ y i - F (i.val • a)) :
    ∃ f : B[X], ∀ i : I, f.eval (F (i.val • t - t)) = y i := by
  letI : Finite (𝓞 L ⧸ P.asIdeal) := (Ideal.absNorm_ne_zero_iff _).mp
    (mt Ideal.absNorm_eq_zero_iff.mp P.ne_bot)
  apply interpolate_exact F (fun i : I ↦ i.val • t - t)
    (fun i j h ↦ separates_inertia («G» := G) P hp ht (sub_left_injective h)) y
  intro z hz
  let n := multiplicity P.asIdeal (Ideal.span {z})
  have hh (b : 𝓞 L) (h : b ∈ P.asIdeal ^ n) : F z ∣ F b := by
    apply transfer_div P F hP hz
    rw [P.intValuation_eq_exp_neg_multiplicity hz]
    exact (P.intValuation_le_pow_iff_mem _ _).mpr h
  obtain ⟨a, ha⟩ := hy n
  obtain ⟨f,hf⟩ := expand_integer («G» := G) P hp ht a n
  refine ⟨(f.map F).comp (X + C (F t)), fun i ↦ ?_⟩
  rw [eval_comp, eval_add, eval_X, eval_C, map_sub, sub_add_cancel, eval_map_apply]
  have hv := hh _ (hf i.val i.property)
  rw [map_sub] at hv
  have h3 := hh _ (Ideal.pow_mem_pow hp n)
  rw [map_pow, map_ofNat] at h3
  simpa using dvd_add (h3.trans (ha i)) hv
end Transfer

/-! ### Comparing the two kinds of inertia -/

section Orbits
open Polynomial
open scoped Classical
variable {B Δ G : Type*} [CommRing B] [Group Δ] [TopologicalSpace Δ] [CompactSpace Δ]
  [MulSemiringAction Δ B] [Group G] [Finite G] (φ : Δ →* G)
  (ho : ∀ x y : B, IsOpen {s : Δ | s • x = y}) (hφ : ∀ g, IsOpen {s | φ s = g})

private lemma finite_open_fibers {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : X → Y) (h : ∀ y, IsOpen {x | f x = y}) : (Set.range f).Finite := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ h
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨f x, rfl⟩)
  refine t.finite_toSet.subset ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
  obtain ⟨hy', he⟩ := Set.mem_iUnion.mp hy
  exact (show f x = y from he).symm ▸ hy'

private def shiftFamily {ι : Type*} (s : Δ) (u : G → ι → B) (g : G) (i : ι) :=
  s • u ((φ s)⁻¹*g) i

omit [TopologicalSpace Δ] [CompactSpace Δ] [Finite G] in
private lemma shift_mul {ι : Type*} (s t : Δ) (u : G → ι → B) :
    shiftFamily φ s (shiftFamily φ t u) = shiftFamily φ (s*t) u := by
  ext
  simp [shiftFamily, mul_smul, mul_assoc]

omit [CompactSpace Δ] in
include ho hφ in
private lemma shift_open {ι : Type*} [Finite ι] (u v : G → ι → B) :
    IsOpen {s | shiftFamily φ s u = v} := by
  have h : {s | shiftFamily φ s u = v} =
      ⋃ a : G, {s | φ s = a} ∩ ⋂ g : G, ⋂ i : ι, {s : Δ | s • u (a⁻¹*g) i = v g i} := by
    ext s
    simp [shiftFamily, funext_iff]
  rw [h]
  exact isOpen_iUnion fun a ↦ (hφ a).inter
    (isOpen_iInter_of_finite fun g ↦ isOpen_iInter_of_finite fun i ↦ ho _ _)

private noncomputable def packTuple {ι : Type*} [Fintype ι] (w : ι → B) : B[X] :=
  ∑ i, monomial ((Fintype.equivFin ι i).val) (w i)

private lemma unpackTuple {ι : Type*} [Fintype ι] (w : ι → B) (i : ι) :
    (packTuple w).coeff ((Fintype.equivFin ι i).val) = w i := by
  simp [packTuple, finsetSum_coeff, coeff_monomial, Fin.val_inj]

variable {k : Type*} [CommRing k] [IsDomain k] (r : B →+* k)

include ho hφ in
/-- For a finite tuple of tests, the coefficients of an orbit polynomial
are equivariant. Equality of their reductions detects the whole tuple at once. -/
private lemma match_tests (z : G)
    (he : ∀ v : G → B, (∀ s g, v (φ s * g) = s • v g) → r (v 1) = r (v z))
    {ι : Type*} [Fintype ι] (u : G → ι → B) :
    ∃ s : Δ, ∀ i, r (u 1 i) = r (shiftFamily φ s u z i) := by
  let S := (finite_open_fibers (fun s ↦ shiftFamily φ s u) (shift_open φ ho hφ u)).toFinset
  have mem (v : G → ι → B) : v ∈ S ↔ ∃ s, shiftFamily φ s u = v :=
    Set.Finite.mem_toFinset _
  have hu : u ∈ S := (mem _).mpr ⟨1, by ext; simp [shiftFamily]⟩
  have perm (s : Δ) (v : G → ι → B) (hv : v ∈ S) : shiftFamily φ s v ∈ S := by
    obtain ⟨t, rfl⟩ := (mem _).mp hv
    exact (mem _).mpr ⟨s*t, (shift_mul φ s t u).symm⟩
  let F (g : G) : Polynomial (Polynomial B) :=
    ∏ v ∈ S, (X - C (packTuple (v g)))
  have hF (s : Δ) (g : G) :
      (F g).map (mapRingHom (MulSemiringAction.toRingHom Δ B s)) = F (φ s * g) := by
    dsimp only [F]
    rw [Polynomial.map_prod]
    refine Finset.prod_bij' (fun v _ ↦ shiftFamily φ s v)
      (fun v _ ↦ shiftFamily φ s⁻¹ v) (perm s) (perm s⁻¹) ?_ ?_ ?_
    · intro v _
      rw [shift_mul, inv_mul_cancel]; ext; simp [shiftFamily]
    · intro v _
      rw [shift_mul, mul_inv_cancel]; ext; simp [shiftFamily]
    · intro v _
      simp [Polynomial.map_sub, coe_mapRingHom, packTuple, Polynomial.map_sum, map_monomial,
        shiftFamily]
  have hf : (F 1).map (mapRingHom r) = (F z).map (mapRingHom r) := by
    ext n l
    simp only [coeff_map, coe_mapRingHom]
    refine he (fun g ↦ ((F g).coeff n).coeff l) (fun s g ↦ ?_)
    rw [← hF, coeff_map, coe_mapRingHom, coeff_map]
    rfl
  have hz (g : G) : eval ((packTuple (u 1)).map r) ((F g).map (mapRingHom r)) =
      ∏ v ∈ S, ((packTuple (u 1)).map r - (packTuple (v g)).map r) := by
    simp only [F, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod,
      eval_sub, eval_X, eval_C, coe_mapRingHom]
  have hh := (hz z).symm
  rw [← hf, hz] at hh
  replace hh := hh.trans (Finset.prod_eq_zero hu (by rw [sub_self]))
  obtain ⟨v, hv, hv'⟩ := Finset.prod_eq_zero_iff.mp hh
  obtain ⟨s, rfl⟩ := (mem v).mp hv
  refine ⟨s, fun i ↦ ?_⟩
  have hh' := congrArg (fun p : k[X] ↦ p.coeff (Fintype.equivFin ι i).val)
    (sub_eq_zero.mp hv')
  simpa only [coeff_map, unpackTuple] using hh'

include ho hφ in
private lemma lift_by_reduction (z : G)
    (he : ∀ v : G → B, (∀ s g, v (φ s * g) = s • v g) → r (v 1) = r (v z)) :
    ∃ s : Δ, φ s = z ∧ ∀ b : B, r (s • b) = r b := by
  let u : G → Option B → B := fun g i ↦ match i with
    | none => if g = 1 then 1 else 0
    | some b => b
  suffices ∃ s : Δ, ∀ i, r (u 1 i) = r (shiftFamily φ s u z i) by
    obtain ⟨s, hs⟩ := this
    refine ⟨s, ?_, fun b ↦ (hs (some b)).symm⟩
    by_contra h
    have h' : (φ s)⁻¹*z ≠ 1 := fun hh ↦ h (inv_mul_eq_one.mp hh)
    simpa [u, shiftFamily, h'] using hs none
  by_contra! h
  let U (i : Option B) := {s : Δ | r (u 1 i) ≠ r (shiftFamily φ s u z i)}
  have hU (i : Option B) : IsOpen (U i) := by
    rw [isOpen_iff_forall_mem_open]
    intro s hs
    have hv : IsOpen {t : Δ | (shiftFamily φ t u z i) = shiftFamily φ s u z i} := by
      have hh : {t : Δ | (shiftFamily φ t u z i) = shiftFamily φ s u z i} =
          ⋃ a : G, {t | φ t = a} ∩ {t : Δ | t • u (a⁻¹*z) i = shiftFamily φ s u z i} := by
        ext t; simp [shiftFamily]
      rw [hh]
      exact isOpen_iUnion fun a ↦ (hφ a).inter (ho _ _)
    exact ⟨_, fun t ht ↦ (show r (u 1 i) ≠ r (shiftFamily φ t u z i) by
      rw [show shiftFamily φ t u z i = _ from ht]; exact hs), hv, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU fun s _ ↦ Set.mem_iUnion.mpr (h s)
  obtain ⟨s, hs⟩ := match_tests φ ho hφ r z he (fun g (i : t) ↦ u g i)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ s))
  obtain ⟨hi', hne⟩ := Set.mem_iUnion.mp hi
  exact hne (hs ⟨i, hi'⟩)
end Orbits

section Approximation
open NumberField IsLocalRing IsDedekindDomain Matrix
open scoped Classical
local notation "Fields" => IntermediateField ℚ (AlgebraicClosure ℚ)
variable (L : Fields) [FiniteDimensional ℚ L] [IsGalois ℚ L]
local notation "G" => (L ≃ₐ[ℚ] L)

/-- Unique interpolation on the full set of embeddings. -/
private lemma eval_iso {A C ι : Type*} [CommRing A] [Field C] [Fintype ι]
    (b : Module.Basis ι ℤ A) (f : ι → A →+* C) (hi : Function.Injective f)
    (w : ι → C) : ∃! c : ι → C, ∀ i, ∑ l, f i (b l) * c l = w i := by
  let E := Matrix.of fun i j ↦ f i (b j)
  have aux (i j : ι) : ∃ x, i ≠ j → f i x ≠ f j x := by
    by_cases he : i = j
    · exact ⟨0, fun h ↦ (h he).elim⟩
    by_contra! h
    exact he (hi (RingHom.ext (fun x ↦ (h x).2)))
  choose x hx using aux
  have hne : E.det ≠ 0 := by
    intro h
    have hd := square_det_dvd_pairs b f x
    rw [show (Matrix.of _).det = (0 : C) from h, zero_pow (by decide : 2 ≠ 0), zero_dvd_iff] at hd
    obtain ⟨i, _, hj⟩ := Finset.prod_eq_zero_iff.mp hd
    obtain ⟨j, _, hij⟩ := Finset.prod_eq_zero_iff.mp hj
    split at hij
    · exact one_ne_zero hij
    · exact hx i j (by assumption) (sub_eq_zero.mp hij)
  have aux' (v : ι → C) : E⁻¹ *ᵥ (E *ᵥ v) = v := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul E (isUnit_iff_ne_zero.mpr hne), one_mulVec]
  refine ⟨E⁻¹ *ᵥ w, ?_, fun v hv ↦ ?_⟩
  · have h : E *ᵥ (E⁻¹ *ᵥ w) = w := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv E (isUnit_iff_ne_zero.mpr hne), one_mulVec]
    exact congrFun h
  · exact (aux' v).symm.trans (congrArg (E⁻¹ *ᵥ ·) (show E *ᵥ v = w from funext hv))

variable {K C B : Type} [Field K] [Field C] [Algebra K C] [CommRing B]
  [IsLocalRing B] [CharZero C]
local notation "Δ" => (C ≃ₐ[K] C)

omit [IsLocalRing B] in
private lemma conjugate_approx [Algebra.IsInvariant K C Δ] [MulSemiringAction Δ B]
    (φ : Δ →* G) (j : B →+* C) (js : ∀ s : Δ, ∀ b, j (s • b) = s (j b))
    (f : L →+* C) (F : 𝓞 L →+* B) (hf : ∀ a : 𝓞 L, f a = j (F a))
    (hf' : ∀ s : Δ, ∀ a : 𝓞 L, F (φ s • a) = s • F a)
    (J : Ideal B) (hd : ∀ y : K, ∃ q : ℚ, ∃ b ∈ J, (q : C) - algebraMap K C y = j b)
    (u : G → B) (hu : ∀ s g, u (φ s * g) = s • u g) :
    ∃ x : L, ∀ g : G, ∃ b : B, f (g x) = j b ∧ b - u g ∈ J := by
  let e : G ≃ Module.Free.ChooseBasisIndex ℤ (𝓞 L) :=
    Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      Module.finrank_eq_card_basis (integralBasis L)])
  let b := (RingOfIntegers.basis L).reindex e.symm
  let E (g : G) := f.comp ((g.toAlgHom.toRingHom).comp (algebraMap (𝓞 L) L))
  have hE (g : G) (a : 𝓞 L) : E g a = j (F (g • a)) := hf (g • a)
  have hi : Function.Injective E := by
    letI := integers_faithful L
    intro g h he
    apply FaithfulSMul.eq_of_smul_eq_smul (α := 𝓞 L)
    intro a
    exact RingOfIntegers.ext (f.injective (DFunLike.congr_fun he a))
  obtain ⟨c, hc, hun⟩ := eval_iso b E hi (fun g ↦ j (u g))
  have descend (i : G) : ∃ y : K, algebraMap K C y = c i := by
    apply Algebra.IsInvariant.isInvariant («G» := Δ)
    intro s
    suffices (fun k ↦ s (c k)) = c from congrFun this i
    apply hun
    intro g
    obtain ⟨g, rfl⟩ := (Equiv.mulLeft (φ s)).surjective g
    change ∑ l, E (φ s * g) (b l) * s (c l) = j (u (φ s * g))
    rw [hu, js, ← hc, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, hE, hE, mul_smul, hf', js]
  choose y hy using descend
  choose q z hz heq using fun i ↦ hd (y i)
  simp_rw [hy] at heq
  refine ⟨∑ l, (b l : L) * (q l : L), fun g ↦ ?_⟩
  let z' := ∑ l, F (g • b l) * z l
  refine ⟨u g + z', ?_, ?_⟩
  · rw [map_add, ← hc]
    simp only [z', map_sum, map_mul, map_ratCast, ← Finset.sum_add_distrib, ← hE]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change E g (b l) * (q l : C) = _
    rw [← heq, ← mul_add, add_sub_cancel]
  · have h : z' ∈ J := Ideal.sum_mem _ fun l _ ↦ Ideal.mul_mem_left _ _ (hz l)
    simpa using h

omit [IsGalois ℚ L] [CharZero C] in
private lemma residue_fraction (P : HeightOneSpectrum (𝓞 L))
    (j : B →+* C) (hj : Function.Injective j)
    (f : L →+* C) (F : 𝓞 L →+* B) (hf : ∀ a : 𝓞 L, f a = j (F a))
    (hP : ∀ a, a ∈ P.asIdeal ↔ residue B (F a) = 0)
    (g : G) (hg : g ∈ P.asIdeal.inertia G)
    (x : L) (b b' : B) (hb : f x = j b) (hb' : f (g x) = j b') :
    residue B b = residue B b' := by
  have hunit (a : 𝓞 L) (ha : a ∉ P.asIdeal) : residue B (F a) ≠ 0 :=
    fun h ↦ ha ((hP a).mpr h)
  have represented : ∃ n d : 𝓞 L, residue B (F d) ≠ 0 ∧ x * d = n := by
    obtain ⟨n, d, h | h⟩ := P.exists_primeCompl_mul_eq_or_mul_eq x
    · exact ⟨n, d, hunit d d.property, h⟩
    have he : b * F n = F d := hj (by
      rw [map_mul, ← hb, ← hf, ← hf, ← map_mul]; exact congrArg f h)
    refine ⟨d, n, fun hh ↦ ?_, h⟩
    exact hunit d d.property (by rw [← he, map_mul, hh, mul_zero])
  obtain ⟨n, d, hd, he⟩ := represented
  have h1 : b * F d = F n := hj (by rw [map_mul, ← hb, ← hf, ← hf, ← map_mul, he])
  have h2 : b' * F (g • d) = F (g • n) := hj (by
    rw [map_mul, ← hb', ← hf, ← hf]
    change f (g x) * f (g (d : L)) = f (g (n : L))
    rw [← map_mul, ← map_mul, he])
  have ha (a : 𝓞 L) : residue B (F (g • a)) = residue B (F a) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← hP]
    exact hg a
  apply mul_right_cancel₀ hd
  rw [← map_mul, h1, ← ha n, ← h2, map_mul, ha]

private lemma integer_approx [Algebra.IsInvariant K C Δ] [MulSemiringAction Δ B]
    [CharZero K] (P : HeightOneSpectrum (𝓞 L)) (φ : Δ →* G) (j : B →+* C)
    (hj : Function.Injective j) (js : ∀ s : Δ, ∀ b, j (s • b) = s (j b))
    (f : L →+* C) (F : 𝓞 L →+* B) (hf : ∀ a : 𝓞 L, f a = j (F a))
    (hf' : ∀ s : Δ, ∀ a : 𝓞 L, F (φ s • a) = s • F a)
    (hP : ∀ a, a ∈ P.asIdeal ↔ residue B (F a) = 0)
    (hd : ∀ y : K, ∃ q : ℚ, ∃ b ∈ maximalIdeal B, (q : C) - algebraMap K C y = j b)
    (u : G → B) (hu : ∀ s g, u (φ s * g) = s • u g) (n : ℕ) :
    ∃ a : 𝓞 L, ∀ g ∈ P.asIdeal.inertia G, (3 : B)^n ∣ u g - F (g • a) := by
  let J := Ideal.span {(3 : B)^n}
  have hd' (y : K) : ∃ q : ℚ, ∃ b ∈ J, (q : C) - algebraMap K C y = j b := by
    obtain ⟨q, b, _, he⟩ := hd (y / 3^n)
    refine ⟨3^n*q, 3^n*b, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), ?_⟩
    rw [map_mul, ← he, map_pow, map_ofNat, map_div₀, map_pow, map_ofNat, Rat.cast_mul,
      Rat.cast_pow, Rat.cast_ofNat, mul_sub, mul_div_cancel₀ _ (by exact pow_ne_zero _ (by norm_num))]
  obtain ⟨x, hx⟩ := conjugate_approx L φ j js f F hf hf' J hd' u hu
  choose b hb he using hx
  have rep : ∃ a d : 𝓞 L, d ∉ P.asIdeal ∧ x * d = a := by
    obtain ⟨a, d, h | h⟩ := P.exists_primeCompl_mul_eq_or_mul_eq x
    · exact ⟨a,d,d.property,h⟩
    have he' : b 1 * F a = F d := hj (by
      rw [map_mul, ← hb, ← hf, ← hf, ← map_mul]; exact congrArg f h)
    refine ⟨d,a,fun ha ↦ d.property ((hP d).mpr ?_),h⟩
    rw [← he', map_mul, (hP _).mp ha, mul_zero]
  obtain ⟨a,d,hd0,hx'⟩ := rep
  have h3 : (3 : 𝓞 L)^n ≠ 0 := by exact pow_ne_zero _ (by norm_num)
  let m := multiplicity P.asIdeal (Ideal.span {(3 : 𝓞 L)^n})
  obtain ⟨r,hr⟩ := P.exists_intValuation_mul_sub_lt (a := d) (b := 1)
    (by rw [HeightOneSpectrum.intValuation_eq_one_iff.mpr hd0, map_one])
    (Multiplicative.ofAdd (-(m : ℤ)))
  have hm := (P.intValuation_le_pow_iff_mem _ m).mp hr.le
  refine ⟨a*r, fun g hg ↦ ?_⟩
  have hdv : F ((3:𝓞 L)^n) ∣ F (g • (1-r*d)) := by
    apply transfer_div P F hP h3
    rw [P.intValuation_eq_exp_neg_multiplicity h3]
    exact (P.intValuation_le_pow_iff_mem _ _).mpr (inertia_preserves P hg hm)
  have hga : b g * F (g • d) = F (g • a) := hj (by
    rw [map_mul, ← hb, ← hf, ← hf]
    change f (g x) * f (g (d : L)) = f (g (a : L))
    rw [← map_mul, ← map_mul, hx'])
  rw [map_pow, map_ofNat, smul_sub, smul_one, smul_mul', map_sub, map_one, map_mul] at hdv
  rw [smul_mul', map_mul, ← hga]
  have hxg : (3:B)^n ∣ b g - u g := Ideal.mem_span_singleton.mp (he g)
  convert dvd_sub (dvd_mul_of_dvd_right hdv (b g)) hxg using 1
  ring

private lemma local_prime [CharZero K] [Algebra.IsInvariant K C Δ] [MulSemiringAction Δ B]
    [TopologicalSpace Δ] [CompactSpace Δ] [ContinuousSMulDiscrete Δ C]
    (φ : Δ →* G) (j : B →+* C) (hj : Function.Injective j)
    (js : ∀ s : Δ, ∀ b, j (s • b) = s (j b))
    (f : L →+* C) (hf : ∀ a : 𝓞 L, ∃ b, j b = f a)
    (hs : ∀ s : Δ, ∀ x : L, f (φ s x) = s (f x))
    (hd : ∀ y : K, ∃ q : ℚ, ∃ b ∈ maximalIdeal B, (q : C) - algebraMap K C y = j b)
    {p : ℕ} (hp : p.Prime) (hpb : (p : B) ∈ maximalIdeal B) :
    ∃ P : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ P.asIdeal ∧
      ∃ F : 𝓞 L →+* B, Function.Injective F ∧
      (∀ a, a ∈ P.asIdeal ↔ residue B (F a) = 0) ∧
      (∀ u : G → B, (∀ s g, u (φ s * g) = s • u g) → ∀ n : ℕ,
        ∃ a : 𝓞 L, ∀ g ∈ P.asIdeal.inertia G, (3 : B)^n ∣ u g - F (g • a)) ∧
      ∀ g ∈ P.asIdeal.inertia G, ∃ s : Δ, (∀ b : B, s • b - b ∈ maximalIdeal B) ∧ φ s = g := by
  choose F' hF' using hf
  let F : 𝓞 L →+* B :=
    { toFun := F'
      map_zero' := hj (by rw [hF', map_zero]; simp)
      map_one' := hj (by rw [hF', map_one]; simp)
      map_add' := fun a b ↦ hj (by rw [hF', map_add, hF', hF']; simp)
      map_mul' := fun a b ↦ hj (by rw [hF', map_mul, hF', hF']; simp) }
  have hF (a : 𝓞 L) : f a = j (F a) := (hF' a).symm
  have hFσ (s : Δ) (a : 𝓞 L) : F (φ s • a) = s • F a :=
    hj (by rw [js, ← hF, ← hF]; exact hs s a)
  let I := RingHom.ker ((residue B).comp F)
  have hpI : (p : 𝓞 L) ∈ I := by
    rw [RingHom.mem_ker, RingHom.comp_apply, map_natCast, residue_eq_zero_iff]
    exact hpb
  have hn : I ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hpI
    exact Nat.cast_ne_zero.mpr hp.ne_zero hpI
  let P : HeightOneSpectrum (𝓞 L) := ⟨I, RingHom.ker_isPrime _, hn⟩
  have hin : Function.Injective F := by
    intro a b h
    exact RingOfIntegers.ext (f.injective (by rw [hF, hF, h]))
  refine ⟨P, hpI, F, hin, fun _ ↦ Iff.rfl,
    integer_approx L P φ j hj js f F hF hFσ (fun _ ↦ Iff.rfl) hd, fun g hg ↦ ?_⟩
  have ho (a b : B) : IsOpen {s : Δ | s • a = b} := by
    have he : {s : Δ | s • a = b} = {s : Δ | s • j a = j b} := by
      ext s
      exact (hj.eq_iff (a := s • a) (b := b)).symm.trans (by rw [js]; rfl)
    rw [he]
    exact ContinuousSMulDiscrete.isOpen_smul_eq _ _ _
  have hφ (h : G) : IsOpen {s | φ s = h} := by
    let b := integralBasis L
    have he : {s | φ s = h} = ⋂ i, {s : Δ | s • f (b i) = f (h (b i))} := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · rintro rfl i; exact (hs _ _).symm
      · intro h'
        have hu : (φ s).toLinearMap = h.toLinearMap :=
          b.ext (fun i ↦ f.injective ((hs s _).trans (h' i)))
        exact AlgEquiv.ext (fun x ↦ LinearMap.congr_fun hu x)
    rw [he]
    exact isOpen_iInter_of_finite fun i ↦ ContinuousSMulDiscrete.isOpen_smul_eq _ _ _
  have he (u : G → B) (hu : ∀ s g, u (φ s * g) = s • u g) :
      residue B (u 1) = residue B (u g) := by
    obtain ⟨x, hx⟩ := conjugate_approx L φ j js f F hF hFσ (maximalIdeal B) hd u hu
    obtain ⟨b, hb, hb'⟩ := hx 1
    obtain ⟨c, hc, hc'⟩ := hx g
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero] at hb' hc'
    rw [← hb', ← hc']
    exact residue_fraction L P j hj f F hF (fun _ ↦ Iff.rfl) g hg x b c hb hc
  obtain ⟨s, hsg, hr⟩ := lift_by_reduction φ ho hφ (residue B) g he
  exact ⟨s, fun b ↦ by rw [← residue_eq_zero_iff, map_sub, hr, sub_self], hsg⟩
end Approximation

section Restriction
open NumberField IsLocalRing IsDedekindDomain
local notation "Fields" => IntermediateField ℚ (AlgebraicClosure ℚ)
variable (L : Fields) [FiniteDimensional ℚ L] [IsGalois ℚ L]
local notation "G" => (L ≃ₐ[ℚ] L)

private lemma completion_prime {K B : Type} [Field K] [CharZero K] [CommRing B] [IsLocalRing B]
    [MulSemiringAction (Field.absoluteGaloisGroup K) B]
    (j : B →+* AlgebraicClosure K) (hj : Function.Injective j)
    (js : ∀ s : Field.absoluteGaloisGroup K, ∀ b, j (s • b) = s (j b))
    (hi : ∀ x : AlgebraicClosure K, IsIntegral ℤ x → ∃ b, j b = x)
    (hd : ∀ y : K, ∃ q : ℚ, ∃ b ∈ maximalIdeal B, (q : AlgebraicClosure K) -
      algebraMap K (AlgebraicClosure K) y = j b)
    {p : ℕ} (hp : p.Prime) (hpb : (p : B) ∈ maximalIdeal B) :
    ∃ P : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ P.asIdeal ∧
      ∃ F : 𝓞 L →+* B, Function.Injective F ∧
      (∀ a, a ∈ P.asIdeal ↔ residue B (F a) = 0) ∧
      (∀ u : G → B, (∀ (s : Field.absoluteGaloisGroup K) g, u ((Field.absoluteGaloisGroup.map (algebraMap ℚ K) s).restrictNormal L * g) = s • u g) → ∀ n : ℕ,
        ∃ a : 𝓞 L, ∀ g ∈ P.asIdeal.inertia G, (3 : B)^n ∣ u g - F (g • a)) ∧
      ∀ g ∈ P.asIdeal.inertia G, ∃ s : Field.absoluteGaloisGroup K,
        (∀ b : B, s • b - b ∈ maximalIdeal B) ∧
        (Field.absoluteGaloisGroup.map (algebraMap ℚ K) s).restrictNormal L = g := by
  let i := algebraMap ℚ K
  let f := (AlgebraicClosure.map i).comp L.val.toRingHom
  let φ := (AlgEquiv.restrictNormalHom (K₁ := AlgebraicClosure ℚ) L).comp
    (Field.absoluteGaloisGroup.map i).toMonoidHom
  refine local_prime L φ j hj js f ?_ ?_ hd hp hpb
  · intro a
    exact hi _ (a.property.map (f.toIntAlgHom))
  · intro s x
    change AlgebraicClosure.map i (algebraMap L (AlgebraicClosure ℚ)
      ((Field.absoluteGaloisGroup.map i s).restrictNormal L x)) = _
    rw [AlgEquiv.restrictNormal_commutes, Field.absoluteGaloisGroup.lift_map]
    rfl

/-- Inertia is allowed in either model of the completion at 2. -/
def TameExponent (H : Subgroup (Γ ℚ)) {p : ℕ} (hp : p.Prime) (m : ℕ) : Prop :=
  (∀ g ∈ inertiaImage hp, g ^ m ∈ H) ∨
    (p = 2 ∧ ∀ σ ∈ AddSubgroup.inertia
      ((IsLocalRing.maximalIdeal Z2bar).toAddSubgroup : AddSubgroup Z2bar)
      (Field.absoluteGaloisGroup ℚ_[2]),
      (Field.absoluteGaloisGroup.map (algebraMap ℚ ℚ_[2]) σ) ^ m ∈ H)

/-- Common ramification conditions on all the fields used below. -/
def RestrictedRamification (H : Subgroup (Γ ℚ)) : Prop :=
  (∀ (p : ℕ) (hp : p.Prime), p ≠ 2 → p ≠ 3 → ∀ g ∈ inertiaImage hp, g ∈ H) ∧
  TameExponent H Nat.prime_two 3

/-- Local-to-global tame different estimate. At primes other than 3, only
exponents 1 and 3 are used. The case m = 1 includes the unramified comparison. -/
def TameDiscriminant : Prop :=
  ∀ (L : Fields) [FiniteDimensional ℚ L] [IsGalois ℚ L],
    let d := Module.finrank ℚ L
    4 ≤ d → 2 ∣ d → RestrictedRamification L.fixingSubgroup → ∀ (p : ℕ) (hp : p.Prime) (m : ℕ),
      (m = 1 ∨ (p = 2 ∧ m = 3) ∨ p = 3) → ¬p ∣ m →
      TameExponent L.fixingSubgroup hp m →
      m * (absDisc L).factorization p ≤ (m-1) * d

private lemma at_adic {p : ℕ} (hp : p.Prime) :
    ∃ P : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ P.asIdeal ∧
      let K := hp.toHeightOneSpectrumRingOfIntegersRat.adicCompletion ℚ
      let O := hp.toHeightOneSpectrumRingOfIntegersRat.adicCompletionIntegers ℚ
      let B := IntegralClosure O (AlgebraicClosure K)
      ∃ F : 𝓞 L →+* B, Function.Injective F ∧
      (∀ a, a ∈ P.asIdeal ↔ residue B (F a) = 0) ∧
      (∀ u : G → B, (∀ (s : Field.absoluteGaloisGroup K) g, u ((Field.absoluteGaloisGroup.map (algebraMap ℚ K) s).restrictNormal L * g) = s • u g) → ∀ n : ℕ,
        ∃ a : 𝓞 L, ∀ g ∈ P.asIdeal.inertia G, (3 : B)^n ∣ u g - F (g • a)) ∧
      ∀ g ∈ P.asIdeal.inertia G, ∃ s ∈ inertiaImage hp, s.restrictNormal L = g := by
  let v := hp.toHeightOneSpectrumRingOfIntegersRat
  let K := v.adicCompletion ℚ
  let O := v.adicCompletionIntegers ℚ
  let C := AlgebraicClosure K
  let B := IntegralClosure O C
  have hP : (p : O) ∈ maximalIdeal O := by
    letI : CharP (ResidueField O) p := rat_residue_char hp
    rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero _ p]
  have hmax : (maximalIdeal B).under O = maximalIdeal O :=
    eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)
  have hpB : (p : B) ∈ maximalIdeal B := by
    rw [← map_natCast (algebraMap O B), ← Ideal.mem_under, hmax]
    exact hP
  have hd (y : K) : ∃ q : ℚ, ∃ b ∈ maximalIdeal B,
      (q : C) - algebraMap K C y = algebraMap B C b := by
    have hn : {z : K | Valued.v (z-y) < 1} ∈ nhds y := by
      refine Valued.mem_nhds.mpr ⟨1, fun z hz ↦ ?_⟩
      exact Valued.v.restrict_lt_one_iff.mp hz
    obtain ⟨z, hq, q, hqz⟩ := mem_closure_iff_nhds.mp (v.denseRange_algebraMap ℚ y) _ hn
    change Valued.v (z - y) < 1 at hq
    have hz : (q : K) = z := by
      exact (map_ratCast (algebraMap ℚ (v.adicCompletion ℚ)) q).symm.trans
        (by simpa using hqz)
    let a : O := ⟨z - y, hq.le⟩
    refine ⟨q, algebraMap O B a, ?_, ?_⟩
    · rw [← Ideal.mem_under, hmax]
      exact (Valuation.mem_maximalIdeal_iff K Valued.v (a := a)).mpr hq
    · rw [← IsScalarTower.algebraMap_apply O B C, IsScalarTower.algebraMap_apply O K C]
      change _ = algebraMap K C (z - y)
      rw [← hz, map_sub, map_ratCast]
  obtain ⟨P, hpP, F, hi, hr, hu, h⟩ := completion_prime L (K := K) (algebraMap B C)
    (fun _ _ h ↦ Subtype.ext h) (fun _ _ ↦ rfl)
    (fun x hx ↦ ⟨⟨x, by
      letI : Algebra ℤ K := Ring.toIntAlgebra K
      exact IsIntegral.map_of_comp_eq (algebraMap ℤ O) (RingHom.id C)
        (by ext; simp) hx⟩, rfl⟩) hd hp hpB
  refine ⟨P, hpP, F, hi, hr, hu, fun g hg ↦ ?_⟩
  obtain ⟨s, hs, he⟩ := h g hg
  exact ⟨_, ⟨s, hs, rfl⟩, he⟩

set_option maxHeartbeats 800000 in
private lemma at_explicit_two :
    ∃ P : HeightOneSpectrum (𝓞 L), (2 : 𝓞 L) ∈ P.asIdeal ∧
      ∀ g ∈ P.asIdeal.inertia G, ∃ s ∈ AddSubgroup.inertia
        ((maximalIdeal Z2bar).toAddSubgroup : AddSubgroup Z2bar)
        (Field.absoluteGaloisGroup ℚ_[2]),
        (Field.absoluteGaloisGroup.map (algebraMap ℚ ℚ_[2]) s).restrictNormal L = g := by
  let K := ℚ_[2]
  let C := AlgebraicClosure K
  letI : MulSemiringAction (Field.absoluteGaloisGroup ℚ_[2]) Z2bar :=
    { (inferInstance : MulAction (Field.absoluteGaloisGroup ℚ_[2]) Z2bar) with
      smul_zero := fun g ↦ Subtype.ext (map_zero g)
      smul_one := fun g ↦ Subtype.ext (map_one g)
      smul_add := fun g a b ↦ Subtype.ext (map_add g a.val b.val)
      smul_mul := fun g a b ↦ Subtype.ext (map_mul g a.val b.val) }
  have h2 : ((2 : ℕ) : Z2bar) ∈ maximalIdeal Z2bar := by
    rw [Valuation.mem_maximalIdeal_iff]
    change spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (Z2bar.subtype 2) < 1
    rw [map_ofNat, ← map_ofNat (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])), spectralNorm_extends]
    have h := Padic.norm_p (p := 2)
    norm_num at h
    norm_num [h]
  have hd (y : K) : ∃ q : ℚ, ∃ b ∈ maximalIdeal Z2bar,
      (q : C) - algebraMap K C y = Z2bar.subtype b := by
    obtain ⟨_, hq, q, rfl⟩ := mem_closure_iff_nhds.mp (Padic.denseRange_ratCast 2 y) _
      (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 by norm_num))
    rw [Metric.mem_ball, dist_eq_norm] at hq
    have hh : Valued.v ((q : C) - algebraMap K C y) < 1 := by
      change spectralNorm K C ((q : C) - algebraMap K C y) < 1
      rw [← map_ratCast (algebraMap K C), ← map_sub, spectralNorm_extends]
      exact hq
    exact ⟨q, ⟨_, hh.le⟩, (Valuation.mem_maximalIdeal_iff _ _).mpr hh, rfl⟩
  obtain ⟨P,hP,_,_,_,_,hh⟩ := completion_prime L (K := K) Z2bar.subtype Z2bar.subtype_injective
    (fun _ _ ↦ rfl) (fun _ hx ↦ (IsIntegrallyClosed.isIntegral_iff (R := Z2bar)).mp
      hx.tower_top) hd Nat.prime_two h2
  exact ⟨P, hP, hh⟩

omit [FiniteDimensional ℚ L] in
private lemma restrict_power {s : Field.absoluteGaloisGroup ℚ} {m : ℕ}
    (h : s ^ m ∈ L.fixingSubgroup) : s.restrictNormal L ^ m = 1 := by
  change (AlgEquiv.restrictNormalHom (K₁ := AlgebraicClosure ℚ) L s)^m = 1
  rw [← map_pow]
  exact AlgEquiv.ext fun x ↦ Subtype.ext ((AlgEquiv.restrictNormal_commutes (s ^ m) L x).trans (h x))

/-- The estimate in fact holds without restrictions on degree, the other
primes, or the prime-to-p exponent. -/
theorem tame_discriminant_at {p m : ℕ} (hp : p.Prime) (hm : ¬p ∣ m)
    (h : TameExponent L.fixingSubgroup hp m) :
    m * (absDisc L).factorization p ≤ (m-1) * Module.finrank ℚ L := by
  rcases h with h | ⟨rfl, h⟩
  · obtain ⟨P, hP, _, _, _, _, hg⟩ := at_adic L hp
    apply tame_at_prime L P hp hP hm
    intro g h'
    obtain ⟨s, hs, rfl⟩ := hg g h'
    exact restrict_power L (h s hs)
  · obtain ⟨P, hP, hg⟩ := at_explicit_two L
    apply tame_at_prime L P hp hP hm
    intro g h'
    obtain ⟨s, hs, rfl⟩ := hg g h'
    exact restrict_power L (h s hs)

theorem tameDiscriminant : TameDiscriminant := by
  intro L _ _ _ _ _ _ _ hp _ _ hm h
  exact tame_discriminant_at L hp hm h
end Restriction

section Averaging
open Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma period_sum {α : Type} (w : α → ℝ) (c : ℝ)
    (h : ∀ s : Finset α, ∑ i ∈ s, w i ≤ c) :
    ∑' i, ENNReal.ofReal (w i) ≤ ENNReal.ofReal c := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let t := s.filter fun i ↦ 0 ≤ w i
  have ht : ∑ i ∈ s, ENNReal.ofReal (w i) = ∑ i ∈ t, ENNReal.ofReal (w i) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni ↦ ?_
    exact ENNReal.ofReal_eq_zero.mpr (le_of_not_ge fun h' ↦ hni (Finset.mem_filter.mpr ⟨hi,h'⟩))
  rw [ht, ← ENNReal.ofReal_sum_of_nonneg (fun i hi ↦ (Finset.mem_filter.mp hi).2)]
  exact ENNReal.ofReal_le_ofReal (h t)

private lemma average_bound (A : Matrix ι ι ℝ) (ha : A.det ≠ 0)
    (w : (ι → ℝ) → ℝ) (hw : Continuous w) (c : ℝ)
    (hs : ∀ (y : ι → ℝ) (s : Finset (ι → ℤ)),
      ∑ z ∈ s, w (A.mulVec (fun i ↦ z i) + y) ≤ c) :
    ∫⁻ x, ENNReal.ofReal (w x) ≤ ENNReal.ofReal c * ENNReal.ofReal |A.det| := by
  let U := univ.pi (fun _ : ι ↦ Ico (0:ℝ) 1)
  let B := A.toLin' '' U
  let a (z : ι → ℤ) := A.toLin' (fun i ↦ z i)
  have hv : volume B = ENNReal.ofReal |A.det| := by
    unfold B
    rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin']
    simp [U, volume_pi_pi, Real.volume_Ico]
  have he : (⋃ z, (fun x ↦ a z + x) '' B) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨v,hv⟩ := (LinearMap.equivOfDetNeZero A.toLin'
      (by rw [LinearMap.det_toLin']; exact ha)).surjective y
    change A.toLin' v = y at hv
    apply mem_iUnion.mpr
    refine ⟨fun i ↦ ⌊v i⌋, _, ⟨fun i ↦ Int.fract (v i), ?_, rfl⟩, ?_⟩
    · exact fun i _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    · dsimp only [a]
      rw [← map_add, ← hv]
      exact congrArg A.toLin' (funext fun i ↦ by simp [add_comm, Int.fract_add_floor])
  let f (x : ι → ℝ) := ENNReal.ofReal (w x)
  have hint (z : ι → ℤ) : ∫⁻ x in (fun x ↦ a z + x) '' B, f x =
      ∫⁻ x in B, f (a z + x) :=
    ((measurePreserving_add_left volume (a z)).setLIntegral_comp_emb
      (MeasurableEquiv.addLeft (a z)).measurableEmbedding f B).symm
  have hh := lintegral_iUnion_le (fun z ↦ (fun x ↦ a z + x) '' B) f (μ := volume)
  rw [he, Measure.restrict_univ] at hh
  simp_rw [hint] at hh
  rw [← lintegral_tsum (f := fun z x ↦ f (a z + x)) (fun z ↦
    (hw.comp (continuous_const.add continuous_id)).measurable.ennreal_ofReal.aemeasurable)] at hh
  refine hh.trans ?_
  rw [← hv, ← setLIntegral_const]
  exact lintegral_mono fun x ↦ period_sum (fun z ↦ w (a z + x)) c (hs x)

omit [DecidableEq ι] in
private lemma conjugate_sum (e : ι ≃ ι) (u v : ι → ℂ)
    (hu : ∀ i, u (e i) = conj (u i)) (hv : ∀ i, v (e i) = conj (v i)) :
    ((∑ i, ((u i).re + (u i).im) * ((v i).re + (v i).im) : ℝ) : ℂ) =
      ∑ i, conj (u i) * v i := by
  rw [Complex.ofReal_sum]
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [two_mul, two_mul]
  conv_lhs => rhs; rw [← e.sum_comp]
  conv_rhs => rhs; rw [← e.sum_comp]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hu, hv]
  apply Complex.ext <;> simp <;> ring

/-- Use real part plus imaginary part on every row. Conjugate pairs
make this an isometry on the real span of the columns. -/
private lemma real_matrix (E : Matrix ι ι ℂ) (he : E.det ≠ 0)
    (hconj : ∀ i, ∃ j, ∀ k, E j k = conj (E i k)) :
    ∃ A : Matrix ι ι ℝ, |A.det| = ‖E.det‖ ∧
      ∀ x : ι → ℝ, ∑ i, (A.mulVec x i)^2 = ∑ i, ‖∑ j, E i j * (x j : ℂ)‖^2 := by
  choose σ hσ using hconj
  have hi : Function.Injective σ := by
    intro i j hij
    by_contra hn
    apply he (Matrix.det_zero_of_row_eq hn ?_)
    exact funext fun k ↦ (starRingEnd ℂ).injective
      (by rw [← hσ, ← hσ, hij])
  let e := Equiv.ofBijective σ ⟨hi, Finite.surjective_of_injective hi⟩
  let A := Matrix.of fun i j ↦ (E i j).re + (E i j).im
  refine ⟨A, ?_, ?_⟩
  · have heq : Complex.ofRealHom.mapMatrix (Aᵀ * A) = Eᴴ * E := by
      ext i j : 2
      change (((Aᵀ * A) i j : ℝ) : ℂ) = _
      simp only [Matrix.mul_apply, transpose_apply, conjTranspose_apply, Complex.star_def]
      exact conjugate_sum e (fun k ↦ E k i) (fun k ↦ E k j) (fun k ↦ hσ k i) (fun k ↦ hσ k j)
    have hd := congrArg Matrix.det heq
    rw [← RingHom.map_det, det_mul, det_transpose, det_mul, det_conjTranspose,
      Complex.star_def, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq] at hd
    have hh : A.det * A.det = ‖E.det‖^2 := Complex.ofReal_injective hd
    nlinarith [sq_abs A.det, abs_nonneg A.det, norm_nonneg E.det]
  · intro x
    let u (i : ι) := ∑ j, E i j * (x j : ℂ)
    have hu (i : ι) : u (e i) = conj (u i) := by
      dsimp only [u]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, Complex.conj_ofReal, ← hσ]; rfl
    have hx (i : ι) : A.mulVec x i = (u i).re + (u i).im := by
      simp [A, mulVec, dotProduct, u, Complex.re_sum, Complex.im_sum, add_mul,
        Finset.sum_add_distrib]
    apply Complex.ofReal_injective
    simp_rw [hx, sq (Complex.re _ + _)]
    rw [conjugate_sum e u u hu hu, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
end Averaging

section Volumes
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology

private def disk (ι : Type) [Fintype ι] (r : ℝ) : Set (ι → ℝ) := {x | ∑ i, (x i)^2 < r}
private noncomputable def weight (ι : Type) [Fintype ι] (r : ℝ) (x : ι → ℝ) :=
  ENNReal.ofReal (r - ∑ i, (x i)^2)
private noncomputable def moment (ι : Type) [Fintype ι] (r : ℝ) :=
  ∫⁻ x, weight ι r x

variable (ι : Type) [Fintype ι]
private lemma measurable_weight (r : ℝ) : Measurable (weight ι r) :=
  (show Continuous (fun x : ι → ℝ ↦ r - ∑ i, (x i)^2) by fun_prop).measurable.ennreal_ofReal

private lemma disk_measurable (r : ℝ) : MeasurableSet (disk ι r) :=
  measurableSet_lt (by fun_prop) measurable_const

private lemma dilation {r : ℝ} (hr : 0 < r) (x : ι → ℝ) :
    ∑ i, ( ((Real.sqrt r)⁻¹ • x) i)^2 = r⁻¹ * ∑ i, (x i)^2 := by
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hr.le,
    Finset.mul_sum]

private lemma scale_rank {n : ℕ} (hd : Fintype.card ι = 2*n) {r : ℝ} (hr : 0 < r) :
    |(((Real.sqrt r)⁻¹) ^ Module.finrank ℝ (ι → ℝ))⁻¹| = r^n := by
  rw [Module.finrank_pi, hd, inv_pow, inv_inv, pow_mul, Real.sq_sqrt hr.le,
    abs_of_pos (by positivity)]

private lemma disk_scale (r : ℝ) :
    volume (disk (Fin 2) r) = ENNReal.ofReal r * volume (disk (Fin 2) 1) := by
  by_cases hr : 0 < r
  · have hs : disk (Fin 2) r =
        (fun x ↦ (Real.sqrt r)⁻¹ • x) ⁻¹' disk (Fin 2) 1 := by
      ext x
      change _ ↔ ∑ i, (((Real.sqrt r)⁻¹ • x) i)^2 < 1
      rw [dilation _ hr, inv_mul_lt_iff₀ hr, mul_one]
      rfl
    rw [hs, Measure.addHaar_preimage_smul _ (by positivity),
      scale_rank _ (n := 1) (by simp) hr, pow_one]
  · have he : disk (Fin 2) r = ∅ := eq_empty_of_forall_notMem fun x ↦
      not_lt.mpr ((le_of_not_gt hr).trans (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)))
    rw [he, measure_empty, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hr), zero_mul]

private lemma moment_scale {n : ℕ} (hd : Fintype.card ι = 2*n) {r : ℝ} (hr : 0 < r) :
    moment ι r = ENNReal.ofReal (r^(n+1)) * moment ι 1 := by
  let f (x : ι → ℝ) := (Real.sqrt r)⁻¹ • x
  have hh (x : ι → ℝ) : weight ι r x = ENNReal.ofReal r * weight ι 1 (f x) := by
    unfold weight f
    rw [dilation ι hr, ← ENNReal.ofReal_mul hr.le, mul_sub, mul_one, mul_inv_cancel_left₀ hr.ne']
  unfold moment
  simp_rw [hh]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_map (measurable_weight ι 1) (show Measurable f by unfold f; fun_prop)]
  unfold f
  rw [Measure.map_addHaar_smul _ (by positivity), scale_rank ι hd hr, lintegral_smul_measure,
    smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hr.le, pow_succ', mul_comm r]

/-- Taking the right difference quotient in the squared radius.
Scaling gives a polynomial, so the limit only involves a geometric sum. -/
private lemma disk_moment {n : ℕ} (hd : Fintype.card ι = 2*n) :
    volume (disk ι 1) ≤ ENNReal.ofReal (n+1 : ℝ) * moment ι 1 := by
  by_cases ht : moment ι 1 = ∞
  · simp [ht, ENNReal.mul_top, show (0:ℝ) < n+1 by positivity]
  let G (r : ℝ) := ∑ i ∈ Finset.range (n+1), r^i
  have hG : Tendsto G (𝓝[>] (1:ℝ)) (𝓝 ((n:ℝ)+1)) := by
    have hc : Continuous G := by unfold G; fun_prop
    simpa [G] using (hc.continuousWithinAt (s := Ioi 1) (x := 1)).tendsto
  apply ge_of_tendsto (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hG) (.inr ht))
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 1 < r at hr
  have hr' : 0 < r - 1 := sub_pos.mpr hr
  have h₀ : 0 ≤ G r := Finset.sum_nonneg fun i _ ↦ pow_nonneg (by linarith) _
  have h₁ : moment ι 1 + ENNReal.ofReal (r-1) * volume (disk ι 1) ≤ moment ι r := by
    unfold moment
    rw [← setLIntegral_const, ← lintegral_indicator (disk_measurable ι 1),
      ← lintegral_add_left (measurable_weight ι 1)]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ disk ι 1
    · rw [indicator_of_mem hx]
      change ∑ i, (x i)^2 < 1 at hx
      unfold weight
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hx.le) hr'.le]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [indicator_of_notMem hx, add_zero]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h₂ : r^(n+1) = 1 + (r-1)*G r := by
    have h := geom_sum₂_mul r 1 (n+1)
    simp only [one_pow, mul_one] at h
    unfold G
    linarith
  rw [moment_scale ι hd (r := r) (by linarith), h₂, ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_mul hr'.le, add_mul, one_mul, mul_assoc] at h₁
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hr').ne'
    ENNReal.ofReal_ne_top).mp (ENNReal.le_of_add_le_add_left ht h₁)

private lemma disk_prod :
    volume (disk (ι ⊕ Fin 2) 1) = moment ι 1 * volume (disk (Fin 2) 1) := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ Fin 2 ↦ ℝ)).symm
  have mp : MeasurePreserving e volume volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ Fin 2 ↦ ℝ)
  have he (x : ι → ℝ) : Prod.mk x ⁻¹' (⇑e ⁻¹' disk (ι ⊕ Fin 2) 1) =
      disk (Fin 2) (1 - ∑ i, (x i)^2) := by
    ext y
    change ∑ i, (e (x,y) i)^2 < 1 ↔ ∑ i, (y i)^2 < 1 - ∑ i, (x i)^2
    rw [Fintype.sum_sum_type, lt_sub_iff_add_lt']
    rfl
  rw [← mp.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_apply ((disk_measurable _ _).preimage e.measurable)]
  simp_rw [he]
  conv_lhs => arg 2; ext x; rw [disk_scale]
  exact lintegral_mul_const _ (measurable_weight ι 1)

private lemma disk_equiv {κ : Type} [Fintype κ] (e : ι ≃ κ) :
    volume (disk ι 1) = volume (disk κ 1) := by
  have mp := volume_preserving_arrowCongr' e (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)
  rw [← mp.measure_preimage_equiv]
  congr 1
  ext x
  change ∑ i, (x i)^2 < 1 ↔ ∑ j, (x (e.symm j))^2 < 1
  rw [e.symm.sum_comp (fun i ↦ (x i)^2)]

private lemma disk_estimate {n : ℕ} (hd : Fintype.card ι = 2*n) :
    volume (disk (Fin 2) 1)^n ≤ ENNReal.ofReal (n.factorial : ℝ) * volume (disk ι 1) := by
  induction n generalizing ι with
  | zero =>
    haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    have he : disk ι 1 = univ := eq_univ_of_forall fun x ↦ by simp [disk]
    simp [he, volume_pi]
  | succ n ih =>
    let κ := Fin (2*n)
    have hk : Fintype.card κ = 2*n := Fintype.card_fin _
    have e : ι ≃ κ ⊕ Fin 2 := Fintype.equivOfCardEq (by rw [Fintype.card_sum, hk, Fintype.card_fin]; omega)
    rw [disk_equiv ι e, disk_prod, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, ENNReal.ofReal_mul (by positivity), pow_succ]
    calc
      _ ≤ (ENNReal.ofReal (n.factorial : ℝ) * volume (disk κ 1)) * volume (disk (Fin 2) 1) :=
        mul_le_mul_left (ih κ hk) _
      _ ≤ (ENNReal.ofReal (n.factorial : ℝ) * (ENNReal.ofReal (n+1 : ℝ) * moment κ 1)) *
          volume (disk (Fin 2) 1) := by gcongr; exact disk_moment κ hk
      _ = _ := by ac_rfl

private lemma moment_bound {n : ℕ} (hd : Fintype.card ι = 2*n) (hn : 2 ≤ n)
    (hb : ENNReal.ofReal (157/50) ≤ volume (disk (Fin 2) 1)) :
    ENNReal.ofReal ((157/50 * n : ℝ)^n * n) ≤ ENNReal.ofReal ((n+1).factorial : ℝ) * moment ι n := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [moment_scale ι hd hp, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    ENNReal.ofReal_mul (p := (n:ℝ)+1) (by positivity), mul_pow, mul_assoc, ← pow_succ, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num)]
  calc
    _ ≤ (ENNReal.ofReal (n.factorial : ℝ) * volume (disk ι 1)) * ENNReal.ofReal ((n:ℝ)^(n+1)) := by
      exact mul_le_mul_left ((pow_le_pow_left' hb n).trans (disk_estimate ι hd)) _
    _ ≤ (ENNReal.ofReal (n.factorial : ℝ) * (ENNReal.ofReal (n+1 : ℝ) * moment ι 1)) *
        ENNReal.ofReal ((n:ℝ)^(n+1)) := by gcongr; exact disk_moment ι hd
    _ = _ := by ac_rfl

end Volumes

section Area
open Matrix MeasureTheory Set
open scoped Classical ENNReal
local notation "V₂" => Fin 2 → ℝ
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

private def triangle : Set (V₂) := {x | 0 < x 1 ∧ x 1 < x 0 ∧ x 0 < 1}
private def wedge (c : ℝ) : Set (V₂) :=
  {x | 0 < x 0 ∧ 0 < x 1 ∧ x 1 < c * x 0 ∧ x 0^2 + x 1^2 < 1}

private lemma matrix_area (A : M₂) (S : Set (V₂)) :
    volume (A.toLin' '' S) = ENNReal.ofReal |A 0 0 * A 1 1 - A 0 1 * A 1 0| * volume S := by
  rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin', Matrix.det_fin_two]

private lemma triangle_area : ENNReal.ofReal (1/2) ≤ volume triangle := by
  let D : Submodule ℝ (V₂) := LinearMap.ker ((LinearMap.proj (0 : Fin 2) : (V₂) →ₗ[ℝ] ℝ) - LinearMap.proj (1 : Fin 2))
  have hD (x : V₂) : x ∈ D ↔ x 0 = x 1 := by simp [D, sub_eq_zero]
  have hd : volume (D : Set (V₂)) = 0 := by
    apply Measure.addHaar_submodule
    intro h
    have h' := (hD ![0,1]).mp (by rw [h]; trivial)
    norm_num at h'
  let A : M₂ := !![0,1;1,0]
  let U := univ.pi (fun _ : Fin 2 ↦ Ioo (0:ℝ) 1)
  have hv : volume U = 1 := by simp [U, volume_pi_pi, Real.volume_Ioo]
  have hu : U ⊆ triangle ∪ (A.toLin' '' triangle) ∪ (D : Set (V₂)) := by
    intro x hx
    obtain ⟨h₀,h₀'⟩ := hx 0 (mem_univ _)
    obtain ⟨h₁,h₁'⟩ := hx 1 (mem_univ _)
    rcases lt_trichotomy (x 0) (x 1) with h | h | h
    · refine Or.inl (Or.inr ⟨![x 1,x 0], ⟨h₀,h,h₁'⟩, ?_⟩)
      ext i
      fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
    · exact Or.inr ((hD _).mpr h)
    · exact Or.inl (Or.inl ⟨h₁,h,h₀'⟩)
  have hh := (measure_mono (μ := volume) hu).trans (measure_union_le _ _)
  rw [hv, hd, add_zero] at hh
  have ht := hh.trans (measure_union_le _ _)
  rw [matrix_area] at ht
  norm_num [A] at ht
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by finiteness)).mp
  rw [two_mul, two_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num
  exact ht

private lemma wedge_start : ENNReal.ofReal (157/6400) ≤ volume (wedge 0.049126) := by
  let A : M₂ := !![1, (-0.001205); 0, (157/3200)]
  have ht : A.toLin' '' triangle ⊆ wedge 0.049126 := by
    rintro _ ⟨x, ⟨h₀,h₁,h₂⟩, rfl⟩
    have hx : (x 0)^2 < 1 := by nlinarith
    simp only [wedge, mem_setOf_eq, A, toLin'_apply, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    nlinarith [mul_pos (sub_pos.mpr h₁) h₀]
  refine le_trans ?_ (measure_mono ht)
  rw [matrix_area]
  calc
    _ = ENNReal.ofReal |A 0 0 * A 1 1 - A 0 1 * A 1 0| * ENNReal.ofReal (1/2) := by
      rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      norm_num [A]
    _ ≤ _ := by gcongr; exact triangle_area

private lemma double_area (A : M₂) {S T : Set (V₂)} (hs : MeasurableSet S)
    (ha : |A 0 0 * A 1 1 - A 0 1 * A 1 0| = 1) (hst : S ⊆ T)
    (hh : ∀ x ∈ S, A.toLin' x ∈ T ∧ A.toLin' x ∉ S) :
    2 * volume S ≤ volume T := by
  have hd : Disjoint (A.toLin' '' S) S := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩
    exact (hh x hx).2
  have h := measure_mono (μ := volume) (union_subset (image_subset_iff.mpr (fun x hx ↦ (hh x hx).1)) hst)
  rw [measure_union hd hs, matrix_area, ha, ENNReal.ofReal_one, one_mul, ← two_mul] at h
  exact h

private lemma wedge_measurable (s : ℝ) : MeasurableSet (wedge s) := by
  simp only [wedge, setOf_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  all_goals apply measurableSet_lt <;> fun_prop

private lemma wedge_step {s c : ℝ} (hs : 0 < s) (hc : s < c) (hu : s < 1)
    (hv : 2*s ≤ c*(1-s^2)) : 2 * volume (wedge s) ≤ volume (wedge c) := by
  let a := (1-s^2)/(1+s^2)
  let b := 2*s/(1+s^2)
  have ha : 0 < a := div_pos (by nlinarith) (by positivity)
  have hb : 0 < b := by unfold b; positivity
  have he : a^2+b^2 = 1 := by unfold a b; field_simp; ring
  have hf : b - s*a = s := by unfold a b; field_simp; ring
  have hg : a + s*b = 1 := by unfold a b; field_simp; ring
  have hh : b ≤ c*a := by
    unfold a b
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hv (by positivity)
  apply double_area !![a,b;b,-a] (wedge_measurable s)
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, of_apply]
    norm_num
    rw [show -(a * a) - b * b = -1 by nlinarith]
    norm_num
  · exact fun x hx ↦ ⟨hx.1,hx.2.1,hx.2.2.1.trans (mul_lt_mul_of_pos_right hc hx.1),hx.2.2.2⟩
  rintro x ⟨h₀,h₁,h₂,h₃⟩
  have hA : 0 < a * x 0 + b * x 1 := by positivity
  have hB : s * (a * x 0 + b * x 1) < b * x 0 + -a * x 1 := by
    linarith only [congrArg (· * x 0) hf, congrArg (· * x 1) hg, h₂]
  have hC : b * x 0 + -a * x 1 < c * (a * x 0 + b * x 1) := by
    linarith only [mul_le_mul_of_nonneg_right hh h₀.le, mul_pos ha h₁,
      mul_pos (hs.trans hc) (mul_pos hb h₁)]
  have hD : (a * x 0 + b * x 1)^2 + (b * x 0 + -a * x 1)^2 < 1 := by
    linarith only [congrArg (· * (x 0^2 + x 1^2)) he, h₃]
  have eq₀ : (Matrix.toLin' !![a,b;b,-a] x) 0 = a * x 0 + b * x 1 := by
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  have eq₁ : (Matrix.toLin' !![a,b;b,-a] x) 1 = b * x 0 + -a * x 1 := by
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  simp only [wedge, mem_setOf_eq, eq₀, eq₁]
  exact ⟨⟨hA,(mul_pos hs hA).trans hB,hC,hD⟩,fun h ↦ hB.not_ge h.2.2.1.le⟩

/-- A rational triangle and seven reflections give the area lower bound. -/
private lemma disk_lower : ENNReal.ofReal (157/50) ≤ volume (disk (Fin 2) 1) := by
  let Q : Set (V₂) := {x | 0 < x 0 ∧ 0 < x 1 ∧ x 0^2 + x 1^2 < 1}
  let U : Set (V₂) := {x | 0 < x 1 ∧ x 0^2 + x 1^2 < 1}
  have hQ : 2 * volume (wedge 1) ≤ volume Q := by
    apply double_area !![0,1;1,0] (wedge_measurable _)
    · norm_num
    · exact fun _ h ↦ ⟨h.1,h.2.1,h.2.2.2⟩
    rintro x ⟨hx,hy,hxy,h⟩
    simp only [Q, wedge, mem_setOf_eq, toLin'_apply, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
    exact ⟨⟨hy,hx,by linarith⟩,by intros; linarith⟩
  have hU : 2 * volume Q ≤ volume U := by
    have hm : MeasurableSet Q := by
      simp only [Q,setOf_and]
      refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
      all_goals apply measurableSet_lt <;> fun_prop
    apply double_area !![-1,0;0,1] hm
    · norm_num
    · exact fun _ h ↦ h.2
    rintro x ⟨hx,hy,h⟩
    simp [Q,U,dotProduct,Fin.sum_univ_two,h,hy, hx.not_gt]
  have hD : 2 * volume U ≤ volume (disk (Fin 2) 1) := by
    have hm : MeasurableSet U := by
      simp only [U,setOf_and]
      refine MeasurableSet.inter ?_ ?_
      all_goals apply measurableSet_lt <;> fun_prop
    apply double_area !![1,0;0,-1] hm
    · norm_num
    · exact fun x h ↦ by simpa only [disk, mem_setOf_eq, Fin.sum_univ_two] using h.2
    rintro x ⟨hy,h⟩
    simp [U,disk,dotProduct,Fin.sum_univ_two,h,hy.not_gt]
  have step (r : ℝ) (A B : ℝ≥0∞) (hr : 0 ≤ r) (ha : ENNReal.ofReal r ≤ A) (hb : 2*A ≤ B) :
      ENNReal.ofReal (2*r) ≤ B := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact (mul_le_mul_right ha 2).trans hb
  have h₁ := step _ _ _ (by norm_num) wedge_start (wedge_step (c := 0.09849)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h₂ := step _ _ _ (by norm_num) h₁ (wedge_step (c := 0.19891)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h₃ := step _ _ _ (by norm_num) h₂ (wedge_step (c := 0.41421)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h₄ := step _ _ _ (by norm_num) h₃ (wedge_step (c := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h₅ := step _ _ _ (by norm_num) h₄ hQ
  have h₆ := step _ _ _ (by norm_num) h₅ hU
  have h₇ := step _ _ _ (by norm_num) h₆ hD
  norm_num at h₇ ⊢
  exact h₇

end Area

section Packing
open Matrix NumberField
open scoped Classical ComplexConjugate
local notation "Fields" => IntermediateField ℚ (AlgebraicClosure ℚ)

/-- Weighted ball averaging for a real lattice in complex coordinates.
Conjugate rows are paired, so the ordinary real covolume is the modulus of
the complex determinant. The coefficient 157/50 rounds pi down. -/
def BallAverage : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ), 2 ≤ n → Fintype.card ι = 2*n →
    ∀ E : Matrix ι ι ℂ, E.det ≠ 0 →
    (∀ i, ∃ j, ∀ k, E j k = conj (E i k)) →
    (∀ (y : ι → ℂ) (s : Finset (ι → ℤ)),
      ∑ z ∈ s, ((n : ℝ) - ∑ i, ‖(∑ j, E i j * (z j : ℂ)) - y i‖^2) ≤ n) →
    ((157:ℝ)*n)^n ≤ 50^n * (n+1).factorial * ‖E.det‖

lemma ballAverage : BallAverage := by
  intro ι _ _ n hn hd E he hc hs
  obtain ⟨A,ha,hx⟩ := real_matrix E he hc
  have hne : A.det ≠ 0 := abs_ne_zero.mp (ha.trans_ne (norm_ne_zero_iff.mpr he))
  let w (x : ι → ℝ) := (n:ℝ) - ∑ i, (x i)^2
  have hw (y : ι → ℝ) (s : Finset (ι → ℤ)) :
      ∑ z ∈ s, w (A.mulVec (fun i ↦ z i) + y) ≤ n := by
    obtain ⟨v, hv⟩ := (LinearMap.equivOfDetNeZero A.toLin'
      (by rw [LinearMap.det_toLin']; exact hne)).surjective y
    change A.mulVec v = y at hv
    refine le_trans (le_of_eq ?_) (hs (fun i ↦ -(∑ j, E i j * (v j : ℂ))) s)
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    unfold w
    rw [← hv, ← Matrix.mulVec_add, hx]
    simp [mul_add, Finset.sum_add_distrib]
  have hu : moment ι n ≤ ENNReal.ofReal n * ENNReal.ofReal ‖E.det‖ := by
    rw [← ha]
    exact average_bound A hne w (by unfold w; fun_prop) n hw
  have h := (moment_bound ι hd hn disk_lower).trans
    (mul_le_mul_right hu (ENNReal.ofReal ((n+1).factorial : ℝ)))
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = 50^n * ((157/50 * n : ℝ)^n * n) := by
      rw [← mul_assoc, ← mul_pow, ← mul_assoc]
      norm_num
    _ ≤ 50^n * (((n+1).factorial : ℝ) * (n * ‖E.det‖)) := by gcongr
    _ = _ := by ring

private lemma real_variance {α : Type} (s : Finset α) (f : α → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s, (f x - f y)^2 ≤ 2 * s.card * ∑ x ∈ s, (f x)^2 := by
  have h (x : α) : ∑ y ∈ s, (f x - f y)^2 =
      s.card * (f x)^2 - 2*f x*(∑ y ∈ s, f y) + ∑ y ∈ s, (f y)^2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, Finset.mul_sum]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  nlinarith [sq_nonneg (∑ x ∈ s, f x)]

private lemma complex_variance {α : Type} (s : Finset α) (f : α → ℂ) :
    ∑ x ∈ s, ∑ y ∈ s, ‖f x - f y‖^2 ≤ 2 * s.card * ∑ x ∈ s, ‖f x‖^2 := by
  have h (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  simp only [h, Complex.sub_re, Complex.sub_im, Finset.sum_add_distrib, mul_add]
  exact add_le_add (real_variance s fun x ↦ (f x).re) (real_variance s fun x ↦ (f x).im)

/-- Blichfeldt's counting argument, with no integration in this step. -/
private lemma packing_sum {α ι : Type} [Fintype ι] (s : Finset α) (f : α → ι → ℂ)
    (n : ℕ) (h : ∀ x y, x ≠ y → 2*(n:ℝ) ≤ ∑ i, ‖f x i - f y i‖^2) :
    ∑ x ∈ s, ((n:ℝ) - ∑ i, ‖f x i‖^2) ≤ n := by
  by_cases hs : s.Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  have hl (x : α) (hx : x ∈ s) :
      (s.card - 1 : ℝ) * (2*n) ≤ ∑ y ∈ s, ∑ i, ‖f x i - f y i‖^2 := by
    rw [← Finset.sum_erase_add _ _ hx]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, add_zero]
    have hh := Finset.sum_le_sum (s := s.erase x) (fun y hy ↦ h x y (Finset.mem_erase.mp hy).1.symm)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hx, Nat.cast_sub hs.card_pos,
      Nat.cast_one] at hh
    exact hh
  have hb := Finset.sum_le_sum hl
  rw [Finset.sum_const, nsmul_eq_mul] at hb
  have hv := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ complex_variance s (fun x ↦ f x i))
  simp only [← Finset.mul_sum] at hv
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i x ↦ ‖f x i‖^2)] at hv
  have hh : (s.card : ℝ) * ((s.card - 1 : ℝ) * (2*n)) ≤
      2 * s.card * ∑ x ∈ s, ∑ i, ‖f x i‖^2 := by
    refine hb.trans (le_trans (le_of_eq ?_) hv)
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < s.card from by exact_mod_cast hs.card_pos)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

private lemma norm_product {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A]
    (b : Module.Basis ι ℤ A) (f : ι → A →+* ℂ)
    (hne : (Matrix.of (fun i j ↦ f i (b j))).det ≠ 0) (x : A) (hx : ∀ i, f i x ≠ 0) :
    1 ≤ ∏ i, ‖f i x‖ := by
  let E := Matrix.of fun i j ↦ f i (b j)
  let N := (Int.castRingHom ℂ).mapMatrix (Algebra.leftMulMatrix b x)
  let D := Matrix.diagonal fun i ↦ f i x
  have he : E * N = D * E := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    change ∑ l, f i (b l) * ((Algebra.leftMulMatrix b x l j : ℤ) : ℂ) = f i x * f i (b j)
    rw [← map_mul]
    conv_rhs => rw [← b.sum_repr (x * b j), map_sum]
    simp_rw [Algebra.leftMulMatrix_eq_repr_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  have hd := congrArg Matrix.det he
  rw [det_mul, det_mul, mul_comm _ E.det] at hd
  have hh := mul_left_cancel₀ hne hd
  unfold N D at hh
  rw [← RingHom.map_det, Matrix.det_diagonal] at hh
  have hn : (Algebra.leftMulMatrix b x).det ≠ 0 := fun h ↦
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx i) (hh.symm.trans (by rw [h, map_zero]))
  rw [← norm_prod, ← hh, Int.coe_castRingHom, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hn

private lemma euclidean_length {ι : Type} [Fintype ι] (u : ι → ℂ)
    (hc : 0 < Fintype.card ι) (h : 1 ≤ ∏ i, ‖u i‖) :
    (Fintype.card ι : ℝ) ≤ ∑ i, ‖u i‖^2 := by
  have hp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hc
  have hh := Real.geom_mean_le_arith_mean Finset.univ (fun _ : ι ↦ 1) (fun i ↦ ‖u i‖^2)
    (by simp) (by simpa using hp) (by intros; positivity)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul,
    Finset.prod_pow] at hh
  have he := (Real.one_le_rpow (one_le_pow₀ (n := 2) h) (by positivity : (0:ℝ) ≤ (Fintype.card ι : ℝ)⁻¹)).trans hh
  simpa using (le_div_iff₀ hp).mp he

/-- Reduction of the lower bound to a volume calculation. The basis matrix
contains all embeddings, so no count of real or complex places is needed. -/
private lemma packing_disc (h : BallAverage) (L : Fields) [FiniteDimensional ℚ L]
    {n : ℕ} (hn : 2 ≤ n) (hd : Module.finrank ℚ L = 2*n) :
    ((157*n)^n)^2 ≤ (50^n * (n+1).factorial)^2 * absDisc L := by
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 L)
  let b := RingOfIntegers.basis L
  have hcard : Fintype.card ι = 2*n := (Module.finrank_eq_card_basis (integralBasis L)).symm.trans hd
  let e : ι ≃ (L →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (hcard.trans
    ((AlgHom.card ℚ L ℂ).trans hd).symm)
  let f (i : ι) := (e i).toRingHom.comp (algebraMap (𝓞 L) L)
  have hf (i : ι) : Function.Injective (f i) :=
    (e i).injective.comp (IsFractionRing.injective (𝓞 L) L)
  let E := Matrix.of fun i j ↦ f i (b j)
  have hi : Function.Injective f := by
    intro i j h'
    apply e.injective
    ext x
    obtain ⟨a,d,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 L) x
    rw [map_div₀, map_div₀, show e i (algebraMap (𝓞 L) L a) = e j (algebraMap (𝓞 L) L a) from
      DFunLike.congr_fun h' a, show e i (algebraMap (𝓞 L) L d) = e j (algebraMap (𝓞 L) L d) from
      DFunLike.congr_fun h' d]
  have hne : E.det ≠ 0 := by
    have aux (i j : ι) : ∃ x, i ≠ j → f i x ≠ f j x := by
      by_contra! hh
      exact (hh 0).1 (hi (RingHom.ext fun x ↦ (hh x).2))
    choose x hx using aux
    have h' := square_det_dvd_pairs b f x
    intro hh
    rw [show (Matrix.of _).det = (0:ℂ) from hh, zero_pow (by decide : 2 ≠ 0), zero_dvd_iff] at h'
    obtain ⟨i,_,hh'⟩ := Finset.prod_eq_zero_iff.mp h'
    obtain ⟨j,_,he⟩ := Finset.prod_eq_zero_iff.mp hh'
    split at he
    · exact one_ne_zero he
    exact hx i j (by assumption) (sub_eq_zero.mp he)
  have hconj (i : ι) : ∃ j, ∀ k, E j k = conj (E i k) := by
    obtain ⟨j, hj⟩ := e.surjective ((Complex.conjAe.toRingEquiv.toRingHom.comp
      (e i).toRingHom).toRatAlgHom)
    refine ⟨j, fun k ↦ ?_⟩
    change e j _ = _
    rw [hj]
    rfl
  have size (y : ι → ℂ) (s : Finset (ι → ℤ)) :
      ∑ z ∈ s, ((n : ℝ) - ∑ i, ‖(∑ j, E i j * (z j : ℂ)) - y i‖^2) ≤ n := by
    apply packing_sum s (fun z i ↦ (∑ j, E i j * (z j : ℂ)) - y i)
    intro z w hw
    let a := b.equivFun.symm (z-w)
    have ha : a ≠ 0 := (map_ne_zero_iff _ b.equivFun.symm.injective).mpr (sub_ne_zero.mpr hw)
    have hh := norm_product b f hne a (fun i ↦ (map_ne_zero_iff _ (hf i)).mpr ha)
    have hu (i : ι) : f i a = ((∑ j, E i j * (z j : ℂ)) - y i) -
        ((∑ j, E i j * (w j : ℂ)) - y i) := by
      rw [sub_sub_sub_cancel_right]
      simp only [a, map_sub, Module.Basis.equivFun_symm_apply, map_sum, map_mul, map_intCast,
        zsmul_eq_mul, E, of_apply, mul_comm]
    have hh' := euclidean_length (fun i ↦ f i a) (by omega) hh
    rw [hcard, Nat.cast_mul, Nat.cast_ofNat] at hh'
    simpa only [hu] using hh'
  have hdet : ‖E.det‖^2 = (absDisc L : ℝ) := by
    rw [← norm_pow, show E.det^2 = _ from (trace_matrix_det b f hne).symm,
      Complex.norm_intCast]
    unfold absDisc
    rw [Nat.cast_natAbs, Int.cast_abs]
  have H := pow_le_pow_left₀ (by positivity) (h ι n hn hcard E hne hconj size) 2
  rw [mul_pow _ ‖E.det‖, hdet] at H
  exact_mod_cast H
end Packing

section Discriminants

open NumberField
local notation "Fields" => IntermediateField ℚ (AlgebraicClosure ℚ)

private lemma disc_le_of_exponents {D a b : ℕ} (hD : 0 < D)
    (h2 : D.factorization 2 ≤ a) (h3 : D.factorization 3 ≤ b)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → D.factorization p = 0) :
    D ≤ 2^a * 3^b := by
  apply Nat.le_of_dvd (by positivity)
  rw [← Nat.factorization_le_iff_dvd hD.ne' (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
  intro p
  by_cases hpr : p.Prime
  · by_cases hp2 : p = 2
    · subst p
      simpa using h2
    by_cases hp3 : p = 3
    · subst p
      simpa using h3
    rw [h p hpr hp2 hp3]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ hpr]
  exact Nat.zero_le _

/-- Comparison without fractional powers or rounded constants.
Here D includes the ten powers of three saved by the wild estimate. -/
private lemma large_disc_contradiction {d D : ℕ} (hd : 0 < d)
    (hl : 33^d ≤ 4^d * D) (hu : D ≤ 2^(2*d/3) * 3^(3*d/2)) : False := by
  have h : D^6 ≤ (2^4 * 3^9)^d := by
    refine (Nat.pow_le_pow_left hu 6).trans ?_
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have h' := Nat.pow_le_pow_left hl 6
  rw [mul_pow, pow_right_comm 33, pow_right_comm 4] at h'
  have hh := h'.trans (Nat.mul_le_mul_left _ h)
  rw [← mul_pow] at hh
  exact (Nat.pow_lt_pow_left (by decide : 4^6 * (2^4 * 3^9) < 33^6) hd.ne').not_ge hh

/-- For d ≥ 6 we have d^d > 2^d d!, by Bernoulli's inequality. -/
private lemma factorial_gap {d : ℕ} (hd : 6 ≤ d) : 2^d * d.factorial < d^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have grow (n : ℕ) : (d+n)*d^n ≤ d*(d+1)^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ, ← mul_assoc d]
        refine le_trans ?_ (Nat.mul_le_mul_right (d+1) ih)
        nlinarith [Nat.zero_le (n*d^n)]
    have h : 2 * d^d ≤ (d+1)^d := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
      convert grow d using 1
      ring
    rw [Nat.factorial_succ, pow_succ, pow_succ]
    calc
      _ = (2 * (2^d * d.factorial)) * (d+1) := by ring
      _ < (2 * d^d) * (d+1) := by gcongr
      _ ≤ _ := Nat.mul_le_mul_right _ h

private lemma small_disc_contradiction {d D : ℕ} (hd : 4 ≤ d) (hd5 : d ≠ 5)
    (hl : 3^d * (d^d)^2 ≤ 4^d * (d.factorial)^2 * D)
    (hu : D ≤ 3^(d-1)) : False := by
  have hh := hl.trans (Nat.mul_le_mul_left _ hu)
  by_cases h : d = 4
  · subst d
    exact (by decide : ¬ 3^4 * (4^4)^2 ≤ 4^4 * (Nat.factorial 4)^2 * 3^(4-1)) hh
  have hlt := Nat.pow_lt_pow_left (factorial_gap (show 6 ≤ d by omega)) (by decide : 2 ≠ 0)
  rw [mul_pow, pow_right_comm 2 d 2] at hlt
  have he := Nat.mul_lt_mul_of_pos_left hlt (by positivity : 0 < 3^d)
  rw [mul_comm (3^d)] at he
  exact he.not_ge (hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))

/-- Two consequences of packing in the integral basis lattice. -/
def DiscriminantLower : Prop :=
  ∀ (L : Fields) [FiniteDimensional ℚ L],
    let d := Module.finrank ℚ L
    4 ≤ d → 2 ∣ d →
    (3^d * (d^d)^2 ≤ 4^d * d.factorial^2 * absDisc L) ∧
    (48 ≤ d → 33^d ≤ 4^d * (absDisc L * 3^10))

private lemma upper_growth (n : ℕ) (hn : 0 < n) : (n+1)^n ≤ 3*n^n := by
  let P (k : ℕ) := n*n+k*n+k*k
  have h (k : ℕ) (hk : k ≤ n) : n^2*(n+1)^k ≤ P k*n^k := by
    induction k with
    | zero => simp [P,sq]
    | succ k ih =>
      have hs : P k * (n+1) ≤ P (k+1) * n := by
        dsimp only [P]
        nlinarith [Nat.mul_le_mul_left k (show k ≤ n by omega)]
      rw [pow_succ (n+1) k, pow_succ n k, ← mul_assoc]
      calc
        _ ≤ P k * n^k * (n+1) := Nat.mul_le_mul_right _ (ih (by omega))
        _ = P k * (n+1) * n^k := by ring
        _ ≤ P (k+1) * n * n^k := Nat.mul_le_mul_right _ hs
        _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
  exact (h n le_rfl).trans_eq (by dsimp [P]; ring)

private lemma factorial_even (n : ℕ) (hn : 2 ≤ n) :
    n^n*(n+1).factorial ≤ (2*n).factorial := by
  by_cases he : n < 4
  · interval_cases n <;> decide
  induction n, le_of_not_gt he using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hh : 3*(n+2) ≤ 2*(2*n+1) := by omega
    rw [show 2*(n+1)=2*n+1+1 by omega, Nat.factorial_succ (2*n+1),
      Nat.factorial_succ (2*n), Nat.factorial_succ (n+1), pow_succ (n+1)]
    calc
      _ ≤ 3*n^n*(n+1)*((n+1+1)*(n+1).factorial) := by
        gcongr; exact upper_growth n (by omega)
      _ = 3*(n+2)*(n+1)*(n^n*(n+1).factorial) := by ring
      _ ≤ 2*(2*n+1)*(n+1)*(2*n).factorial := by
        gcongr; exact ih (by omega) (by omega)
      _ = _ := by ring

private lemma weak_of_pack {n D : ℕ} (hn : 2 ≤ n)
    (h : ((157*n)^n)^2 ≤ (50^n * (n+1).factorial)^2 * D) :
    3^(2*n)*((2*n)^(2*n))^2 ≤ 4^(2*n)*(2*n).factorial^2*D := by
  have he : ((3*n)^n)^2 ≤ (n+1).factorial^2*D := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (50^n)^2 by positivity)
    rw [← mul_pow, ← mul_pow, ← mul_assoc ((50^n)^2), ← mul_pow (50^n)]
    exact le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) n) 2) h
  calc
    _ = 4^(2*n)*(n^n)^2*((3*n)^n)^2 := by
      rw [mul_pow 3 n, mul_pow 2 n, mul_pow (3^n), mul_pow (2^(2*n)),
        ← pow_mul 3 n, mul_comm n 2, show 4=2^2 by rfl,
        pow_right_comm 2 2 (2*n), pow_mul n 2 n, pow_right_comm n 2 n]
      ring
    _ ≤ 4^(2*n)*(n^n)^2*((n+1).factorial^2*D) := Nat.mul_le_mul_left _ he
    _ = 4^(2*n)*(n^n*(n+1).factorial)^2*D := by ring
    _ ≤ _ := by gcongr; exact factorial_even n hn

/-- Five binomial terms bound the growth of the packing constant. -/
private lemma growth_64 (d : ℕ) (hd : 64 ≤ d) : 267 * d^d ≤ 100 * (d+1)^d := by
  let a : ℤ := d
  have ha : 64 ≤ a := by omega
  let P (x : ℤ) := 24*a^4 + 24*x*a^3 + 12*x*(x-1)*a^2 + 4*x*(x-1)*(x-2)*a + x*(x-1)*(x-2)*(x-3)
  have h (n : ℕ) : P n * a^n ≤ 24*a^4*(a+1)^n := by
    induction n with
    | zero => simp [P]
    | succ n ih =>
      have hn : 0 ≤ (n : ℤ) * (n-1) * (n-2) * (n-3) := by
        by_cases h : n < 3
        · interval_cases n <;> norm_num
        exact mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
      have hstep : P (↑(n+1 : ℕ)) * a ≤ P n * (a+1) := by
        simp only [P, Nat.cast_add, Nat.cast_one]
        linarith only [hn]
      rw [pow_succ a n, pow_succ (a+1) n, ← mul_assoc (24*a^4)]
      calc
        _ = P (↑(n+1 : ℕ)) * a * a^n := by ring
        _ ≤ P n * (a+1) * a^n := mul_le_mul_of_nonneg_right hstep
          (pow_nonneg (by omega) _)
        _ = P n * a^n * (a+1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (by omega)
  have hP : 267*(24*a^4) ≤ 100*P a := by
    dsimp only [P]
    linarith only [mul_nonneg (show 0 ≤ 92*a-3000 by omega) (show 0 ≤ a^3 by positivity),
      mul_nonneg (show 0 ≤ 1900*a-600 by omega) (show 0 ≤ a by omega)]
  have he : 267 * a^d ≤ 100 * (a+1)^d := by
    apply le_of_mul_le_mul_left _ (show 0 < 24*a^4 by positivity)
    have ht := mul_le_mul_of_nonneg_right hP (pow_nonneg (show 0 ≤ a by omega) d)
    have hu : P a * a^d ≤ 24*a^4*(a+1)^d := h d
    linarith only [ht, hu]
  unfold a at he
  exact_mod_cast he

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private lemma factorial_24 (n : ℕ) (hn : 24 ≤ n) :
    1650^n * (n+1).factorial ≤ 3^5*(628*n)^n := by
  by_cases hn' : n < 64
  · interval_cases n <;> decide
  clear hn
  induction n, le_of_not_gt hn' using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    specialize ih (by omega)
    have hh : 1650*(n+2)*n^n ≤ 628*(n+1)*(n+1)^n := by
      have hm : 1650*(n+2)*100 ≤ 628*(n+1)*267 := by omega
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 100 by decide)
      calc
        _ = 1650*(n+2)*100*n^n := by ring
        _ ≤ 628*(n+1)*267*n^n := Nat.mul_le_mul_right _ hm
        _ = 628*(n+1)*(267*n^n) := by ring
        _ ≤ 628*(n+1)*(100*(n+1)^n) := Nat.mul_le_mul_left _ (growth_64 n hn)
        _ = _ := by ring
    rw [pow_succ 1650, Nat.factorial_succ (n+1), pow_succ (628*(n+1))]
    calc
      _ = 1650*(n+2)*(1650^n*(n+1).factorial) := by ring
      _ ≤ 1650*(n+2)*(3^5*(628*n)^n) := Nat.mul_le_mul_left _ ih
      _ = 3^5*628^n*(1650*(n+2)*n^n) := by rw [mul_pow]; ring
      _ ≤ 3^5*628^n*(628*(n+1)*(n+1)^n) := Nat.mul_le_mul_left _ hh
      _ = _ := by rw [mul_pow]; ring

/-- The factor 3^10 here is exactly what the strengthened wild estimate saves. -/
private lemma strong_of_pack {n D : ℕ} (hn : 24 ≤ n)
    (h : ((157*n)^n)^2 ≤ (50^n * (n+1).factorial)^2 * D) :
    33^(2*n) ≤ 4^(2*n)*(D*3^10) := by
  have hh : 33^n*(50^n*(n+1).factorial) ≤ 3^5*(4^n*(157*n)^n) := by
    rw [← mul_assoc, ← mul_pow, ← mul_pow, ← mul_assoc 4]
    exact factorial_24 n hn
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (50^n*(n+1).factorial)^2 by positivity)
  calc
    _ = (33^n*(50^n*(n+1).factorial))^2 := by rw [mul_pow (33^n), ← pow_mul 33 n, mul_comm n 2]
    _ ≤ (3^5*(4^n*(157*n)^n))^2 := Nat.pow_le_pow_left hh _
    _ = (3^5*4^n)^2*((157*n)^n)^2 := by rw [← mul_assoc, mul_pow]
    _ ≤ (3^5*4^n)^2*((50^n*(n+1).factorial)^2*D) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [mul_pow (3^5), ← pow_mul 4 n, mul_comm n 2]; ring

theorem lower_of_packing (hb : BallAverage) : DiscriminantLower := by
  intro L _ d hd he
  obtain ⟨n, hn⟩ := he
  have hp := packing_disc hb L (n := n) (by omega) hn
  constructor
  · rw [hn]
    exact weak_of_pack (by omega) hp
  intro h48
  rw [hn]
  exact strong_of_pack (by omega) hp

private lemma no_other_primes (ht : TameDiscriminant) (L : Fields)
    [FiniteDimensional ℚ L] [IsGalois ℚ L] (hd : 4 ≤ Module.finrank ℚ L)
    (he : 2 ∣ Module.finrank ℚ L)
    (h : RestrictedRamification L.fixingSubgroup) :
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → (absDisc L).factorization p = 0 := by
  intro p hp hp2 hp3
  have hh := ht L hd he h p hp 1 (.inl rfl) hp.not_dvd_one
    (.inl fun g hg ↦ by rw [pow_one]; exact h.1 p hp hp2 hp3 g hg)
  simpa using hh

private lemma tame_two (H : Subgroup (Γ ℚ)) (h : ∀ g ∈ twoInertiaOnKernel, g^3 ∈ H) :
    TameExponent H Nat.prime_two 3 :=
  .inr ⟨rfl, fun σ hσ ↦ h _ ⟨explicit_two_cyclo σ hσ, σ, hσ, rfl⟩⟩

private lemma smallFieldBounds_of_discriminants (ht : TameDiscriminant)
    (hl : DiscriminantLower) : SmallFieldBounds := by
  have hgal' (k : Type) [Field k] [CharZero k] : IsGalois k (AlgebraicClosure k) := inferInstance
  letI : IsGalois ℚ (AlgebraicClosure ℚ) := hgal' ℚ
  have aux (L : Fields) := InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L
  have aux2 (L : Fields) := InfiniteGalois.fixedField_fixingSubgroup L
  intro L hfin hgal
  let d := Module.finrank ℚ L
  let D := absDisc L
  have ho : L.fixingSubgroup.index = d := by
    let H : Subgroup (Γ ℚ) := L.fixingSubgroup
    obtain ⟨hop, hnorm⟩ := (aux L).mpr
      ⟨hfin, hgal⟩
    have hh := (fixed_field_data H hop hnorm).2.2.2
    rwa [show IntermediateField.fixedField H = L from aux2 L] at hh
  constructor
  · intro h h6
    have hd : 4 ≤ d := by change d = 6 at h6; omega
    have he : 2 ∣ d := by change d = 6 at h6; omega
    have hr : RestrictedRamification L.fixingSubgroup := by
      refine ⟨fun p hp hp2 hp3 ↦ ?_, .inl (by simpa using h 2 Nat.prime_two)⟩
      simpa only [if_neg hp2, if_neg hp3, pow_one] using! h p hp
    have hmin := (hl L hd he).1
    have h2 := ht L hd he hr 2 Nat.prime_two 3 (by simp) (by decide) hr.2
    have h3 := ht L hd he hr 3 Nat.prime_three 2 (by simp) (by decide)
      (.inl (by simpa using h 3 Nat.prime_three))
    have hrest := no_other_primes ht L hd he hr
    rw [h6] at hmin h2 h3
    have hmax := disc_le_of_exponents (D := absDisc L) (a := 4) (b := 3)
      (by norm_num [Nat.factorial] at hmin; omega) (by omega) (by omega) hrest
    norm_num [Nat.factorial] at hmin hmax
    omega
  · intro h h2 he h3
    by_contra! hgt
    have hd : 4 ≤ d := by change 2 ∣ d at he; change 2 < d at hgt; omega
    have hr : RestrictedRamification L.fixingSubgroup := ⟨h, tame_two _ h2⟩
    have hmin := (hl L hd he).1
    have hpos : 0 < D := by
      by_contra! hh
      have hz : absDisc L = 0 := Nat.eq_zero_of_le_zero hh
      rw [hz, mul_zero] at hmin
      exact (by positivity : 0 < 3^d * (d^d)^2).not_ge hmin
    have hnorm := (aux L).mpr
      ⟨hfin, hgal⟩ |>.2
    have hx := ht L hd he hr 2 Nat.prime_two 1 (by simp) (by decide) (by
      exact .inr ⟨rfl, fun σ hσ ↦ by
        rw [pow_one]
        let g := Field.absoluteGaloisGroup.map (algebraMap ℚ ℚ_[2]) σ
        let q := QuotientGroup.mk' L.fixingSubgroup
        have hcube : q g ^ 3 = 1 := by
          rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          exact h2 g ⟨explicit_two_cyclo σ hσ, σ, hσ, rfl⟩
        have horder := orderOf_dvd_of_pow_eq_one hcube
        rcases (Nat.dvd_prime Nat.prime_three).mp horder with h1 | h3'
        · have heq := orderOf_eq_one_iff.mp h1
          unfold q at heq
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at heq
          exact heq
        · have hdiv : orderOf (q g) ∣ L.fixingSubgroup.index := orderOf_dvd_natCard _
          rw [h3', ho] at hdiv
          exact (h3 hdiv).elim⟩)
    have hy := ht L hd he hr 3 Nat.prime_three d (by simp [d]) h3
      (.inl fun g _ ↦ by rw [← ho]; exact L.fixingSubgroup.pow_index_mem g)
    have hy' : D.factorization 3 ≤ d-1 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
      rw [mul_comm d (d-1)]
      exact hy
    have hmax := disc_le_of_exponents (a := 0) hpos (by simpa using hx) hy'
      (no_other_primes ht L hd he hr)
    exact small_disc_contradiction hd (by change 2 ∣ d at he; omega) hmin
      (by simpa using hmax)

end Discriminants

section SmallFields

private lemma fixed_field_bounds (hb : SmallFieldBounds) (H : Subgroup (Γ ℚ))
    (ho : IsOpen (H : Set (Γ ℚ))) (hn : H.Normal) : FieldExclusions H H.index := by
  obtain ⟨hfin, hgal, hfix, he⟩ := fixed_field_data H ho hn
  exact (congrArg₂ FieldExclusions hfix he.symm).mp (hb _ hfin hgal)

private lemma cyclo_kernel_index : cycloUnitsThree.ker.index = 2 := by
  let v := Nat.prime_two.toHeightOneSpectrumRingOfIntegersRat
  let g := Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ)) (Frob v)
  have he : (cycloUnitsThree g).val = 2 := by
    change PadicInt.toZMod (cyclotomicCharacter (AlgebraicClosure ℚ) 3 g.toRingEquiv).val = 2
    rw [cyclotomic_three_frob Nat.prime_two (by decide), map_natCast]
    rfl
  have hs : Function.Surjective cycloUnitsThree := by
    intro u
    have h : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = 2 := by decide
    rcases h u u.ne_zero with hu | hu
    · exact ⟨1, by rw [map_one]; exact Units.ext hu.symm⟩
    · exact ⟨g, Units.ext (he.trans hu.symm)⟩
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs, Subgroup.card_top,
    Nat.card_units, Nat.card_zmod]

/-- A nonzero scalar cocycle on the cyclotomic kernel would cut out a sextic
Galois field. Restriction to the kernel removes the twist. -/
private lemma zero_on_cyclo_kernel (hb : SmallFieldBounds)
    {χ : (Γ ℚ) → ZMod 3} (ht : ∀ g ∈ cycloUnitsThree.ker, χ g = 1)
    (a : (Γ ℚ) → ZMod 3) (hc : IsLocallyConstant a) (hs : ∀ g ∈ oddInertia, a g = 0)
    (hm : ∀ g h, a (g * h) = a h + χ h * a g) :
    ∀ g ∈ cycloUnitsThree.ker, a g = 0 := by
  let K := cycloUnitsThree.ker
  have h1 : a 1 = 0 := by
    have h := hm 1 1
    simpa [ht 1 (one_mem _)] using h
  let φ : K →* Multiplicative (ZMod 3) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (a g)
      map_one' := congrArg Multiplicative.ofAdd h1
      map_mul' := fun g h ↦ by
        change Multiplicative.ofAdd (a (g.val * h.val)) =
          Multiplicative.ofAdd (a g.val + a h.val)
        rw [hm, ht _ h.property, one_mul, add_comm] }
  let H := φ.ker.map K.subtype
  have hmem (g : (Γ ℚ)) : g ∈ H ↔ g ∈ K ∧ a g = 0 := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, hx⟩
    · rintro ⟨hg, ha⟩
      exact ⟨⟨g, hg⟩, ha, rfl⟩
  have ho : IsOpen (H : Set (Γ ℚ)) := by
    have he : (H : Set (Γ ℚ)) = (K : Set (Γ ℚ)) ∩ {x | a x = 0} := Set.ext hmem
    rw [he]
    exact cyclo_kernel_open.inter (hc.isOpen_fiber 0)
  have hn : H.Normal := by
    constructor
    intro x hx u
    obtain ⟨hk, hz⟩ := (hmem x).mp hx
    apply (hmem _).mpr
    refine ⟨Subgroup.Normal.conj_mem (inferInstance : K.Normal) x hk u, ?_⟩
    rw [hm, hm, hz, ht _ hk, one_mul, zero_add, ← hm, mul_inv_cancel, h1]
  have hram : ∀ (p : ℕ) (hp : p.Prime), ∀ g ∈ inertiaImage hp,
      g ^ (if p = 2 then 3 else if p = 3 then 2 else 1 : ℕ) ∈ H := by
    intro p hp g hg
    apply (hmem _).mpr
    by_cases hp2 : p = 2
    · rw [if_pos hp2]
      have hk : g ∈ K := cyclo_inertia hp (by omega) g hg
      refine ⟨K.pow_mem hk _, ?_⟩
      rw [pow_succ, pow_two, hm, hm, ht _ hk, one_mul, one_mul]
      exact (show ∀ x : ZMod 3, x + (x + x) = 0 by decide) _
    have hz := hs g ⟨p, hp, hp2, hg⟩
    rw [if_neg hp2]
    by_cases hp3 : p = 3
    · rw [if_pos hp3]
      constructor
      · change cycloUnitsThree (g ^ 2) = 1
        rw [map_pow]
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        exact (show ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1 by decide) _ (Units.ne_zero _)
      · rw [pow_two, hm, hz, mul_zero, zero_add]
    rw [if_neg hp3, pow_one]
    exact ⟨cyclo_inertia hp hp3 g hg, hz⟩
  intro g hg
  by_contra ha
  have hsur : Function.Surjective φ := by
    intro y
    have hall : ∀ x z : ZMod 3, x ≠ 0 → z = 0 ∨ z = x ∨ z = x + x := by decide
    rcases hall (a g) y.toAdd ha with h | h | h
    · exact ⟨1, by rw [map_one]; exact congrArg Multiplicative.ofAdd h.symm⟩
    · exact ⟨⟨g, hg⟩, congrArg Multiplicative.ofAdd h.symm⟩
    · exact ⟨⟨g, hg⟩ * ⟨g, hg⟩, by rw [map_mul]; exact congrArg Multiplicative.ofAdd h.symm⟩
  apply (fixed_field_bounds hb H ho hn).1 hram
  have hcard : Nat.card (Multiplicative (ZMod 3)) = 3 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 3)
  rw [Subgroup.index_map_subtype, Subgroup.index_ker φ, MonoidHom.range_eq_top.mpr hsur,
    Subgroup.card_top, hcard, cyclo_kernel_index]

/-- The two quadratic Frobenius lifts show that inertia at 3 meets the other coset of the
cyclotomic kernel, so vanishing on that kernel suffices. -/
theorem scalarVanishing_of_small_fields (hb : SmallFieldBounds) {χ : (Γ ℚ) → ZMod 3}
    (ht : ∀ g ∈ cycloUnitsThree.ker, χ g = 1) : ScalarVanishing χ oddInertia := by
  intro a hc hs hm g
  have hz := zero_on_cyclo_kernel hb ht a hc hs hm
  by_cases hg : g ∈ cycloUnitsThree.ker
  · exact hz g hg
  obtain ⟨s, h3, hne⟩ := cyclo_nontrivial_inertia
  have hs' : s ∈ oddInertia := ⟨3, Nat.prime_three, by decide, h3⟩
  have hprod := outside_product hne hg
  have e := hz _ hprod
  rwa [hm, hs s hs', mul_zero, add_zero] at e

end SmallFields

section Reduction

open IsLocalRing TensorProduct
local notation "v₃" => Nat.prime_three.toHeightOneSpectrumRingOfIntegersRat

/-- Flat prolongations transport across two equivariant reductions with the same kernel. -/
private lemma flat_of_same_kernel {A B R V M N : Type*}
    [CommRing A] [TopologicalSpace A] [CommRing B] [TopologicalSpace B]
    [CommRing R] [TopologicalSpace R] [AddCommGroup V] [Module R V]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    (ρ : GaloisRep ℚ R V) (τ : GaloisRep ℚ A M) (υ : GaloisRep ℚ B N)
    (q : V →+ M) (r : V →+ N) (hq : Function.Surjective q) (hr : Function.Surjective r)
    (hk : ∀ x, q x = 0 ↔ r x = 0)
    (he : ∀ g x, τ.toLocal v₃ g (q x) = q (ρ.toLocal v₃ g x))
    (hf : ∀ g x, υ.toLocal v₃ g (r x) = r (ρ.toLocal v₃ g x))
    (h : τ.HasFlatProlongationAt v₃) : υ.HasFlatProlongationAt v₃ := by
  obtain ⟨s, hs⟩ := hq.hasRightInverse
  let e : M → N := r ∘ s
  have hqr (x y) : q x = q y ↔ r x = r y := by
    rw [← sub_eq_zero, ← map_sub, hk, map_sub, sub_eq_zero]
  have ec (x) : e (q x) = r x := (hqr _ _).mp (hs _)
  have eb : Function.Bijective e := by
    constructor
    · intro x y
      obtain ⟨x, rfl⟩ := hq x
      obtain ⟨y, rfl⟩ := hq y
      rw [ec, ec, hqr]
      exact id
    · intro y
      obtain ⟨x, rfl⟩ := hr y
      exact ⟨q x, ec x⟩
  have eadd (x y : M) : e (x + y) = e x + e y := by
    obtain ⟨x, rfl⟩ := hq x
    obtain ⟨y, rfl⟩ := hq y
    rw [← map_add, ec, ec, ec, map_add]
  let E : (τ.toLocal v₃).Space →+[Field.absoluteGaloisGroup ((v₃).adicCompletion ℚ)]
      (υ.toLocal v₃).Space :=
    { toFun := e
      map_zero' := by simpa using! ec 0
      map_add' := eadd
      map_smul' := by
        intro g x
        change e (τ.toLocal v₃ g x) = υ.toLocal v₃ g (e x)
        obtain ⟨x, rfl⟩ := hq x
        rw [he, ec, ec, hf] }
  obtain ⟨G, hG, hHopf, hFlat, hFin, hEt, f, hbij⟩ := h
  exact ⟨G, hG, hHopf, hFlat, hFin, hEt, E.comp f, eb.comp hbij⟩

end Reduction

/-- All ring maps from the rationals agree, including the one chosen by `toLocal`. -/
private lemma toLocal_rat {R V : Type*} [CommRing R] [TopologicalSpace R] [AddCommGroup V]
    [Module R V] (ρ : GaloisRep ℚ R V)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (σ : Field.absoluteGaloisGroup (v.adicCompletion ℚ)) :
    ρ.toLocal v σ = ρ (Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ)) σ) := by
  unfold GaloisRep.toLocal
  change _ = ρ.map (algebraMap ℚ (v.adicCompletion ℚ)) σ
  exact congrArg (fun i : ℚ →+* v.adicCompletion ℚ ↦ ρ.map i σ) (RingHom.ext_rat _ _)

section Residual

open IsLocalRing TensorProduct
universe v

/-- In dimension two an involution of determinant one is scalar. -/
private lemma involution_commutes {k W : Type*} [Field k] [CharP k 3] [AddCommGroup W]
    [Module k W] [Module.Finite k W] (hW : Module.rank k W = 2)
    (A : Module.End k W) (hA : A ^ 2 = 1) (hd : LinearMap.det A = 1)
    (U : Module.End k W) : A * U = U * A := by
  let b := Module.finBasisOfFinrankEq k W (show Module.finrank k W = 2 by
    apply Module.finrank_eq_of_rank_eq
    simpa using hW)
  let M := LinearMap.toMatrix b b A
  have h1 : M * M = 1 := by
    unfold M
    rw [← LinearMap.toMatrix_mul, ← pow_two, hA, LinearMap.toMatrix_one]
  have h2 : M * M.adjugate = 1 := by
    rw [Matrix.mul_adjugate, show M.det = 1 from (LinearMap.det_toMatrix b A).trans hd, one_smul]
  have he : M = M.adjugate := by
    calc
      M = M * (M * M.adjugate) := by rw [h2, mul_one]
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  rw [Matrix.adjugate_fin_two] at he
  have hn : (2 : k) ≠ 0 := by
    have h3 := CharP.cast_eq_zero k 3
    intro h
    have h' : (1 : k) = 0 := by linear_combination h3 - h
    exact one_ne_zero h'
  have h01 : M 0 1 = 0 := by
    have e : M 0 1 = - M 0 1 := congrFun (congrFun he 0) 1
    exact (mul_eq_zero.mp (show (2 : k) * M 0 1 = 0 by linear_combination e)).resolve_left hn
  have h10 : M 1 0 = 0 := by
    have e : M 1 0 = - M 1 0 := congrFun (congrFun he 1) 0
    exact (mul_eq_zero.mp (show (2 : k) * M 1 0 = 0 by linear_combination e)).resolve_left hn
  have hd' : M 0 0 = M 1 1 := congrFun (congrFun he 0) 0
  have ha : A = (M 1 1) • (1 : Module.End k W) := by
    apply (LinearMap.toMatrix b b).injective
    rw [map_smul, LinearMap.toMatrix_one]
    change M = _ • _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hd', h01, h10]
  rw [ha, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- In a small group with central involutions there is only one Sylow
3-subgroup. Four conjugates would require a normalizer of order at least six. -/
private lemma unique_sylow_three {G : Type*} [Group G] [Finite G]
    (hc : ∀ x : G, x^2 = 1 → ∀ y : G, x*y = y*x)
    (hlt : Nat.card G < 21) : Subsingleton (Sylow 3 G) := by
  let P : Sylow 3 G := Classical.choice (Sylow.nonempty)
  let S : Subgroup G := P
  let N := Subgroup.normalizer (S : Set G)
  have hcon : N.index % 3 = 1 := by
    have h := card_sylow_modEq_one 3 G
    rw [P.card_eq_index_normalizer] at h
    exact h
  have hne : N.index = 1 := by
    by_contra hn
    have hn4 : 4 ≤ N.index := by omega
    have hs : 3 ∣ Nat.card S := by
      obtain ⟨n, h⟩ := P.isPGroup'.exists_card_eq
      change Nat.card S = 3^n at h
      cases n with
      | zero =>
        have hu := (Nat.card_eq_one_iff_unique.mp h).1
        have hb : S = ⊥ := by
          exact bot_unique fun x hx ↦ show x = 1 from
            congrArg Subtype.val (hu.elim (⟨x,hx⟩ : S) 1)
        have he : N = ⊤ := by
          apply top_unique
          intro g _
          rw [show N = Subgroup.normalizer (S : Set G) from rfl, hb]
          apply Subgroup.mem_normalizer_iff.mpr
          intro y
          simp [mul_inv_eq_one]
        rw [he, Subgroup.index_top] at hn
        contradiction
      | succ n => rw [h, pow_succ]; exact dvd_mul_left _ _
    have hn3 : 3 ∣ Nat.card N := hs.trans (Subgroup.card_dvd_of_le Subgroup.le_normalizer)
    have hpos := Nat.le_of_dvd (Nat.card_pos (α := N)) hn3
    have hmul := N.card_mul_index
    have hn7 : N.index < 7 := by nlinarith
    have hn' : N.index = 4 := by omega
    rw [hn'] at hmul
    letI := Fintype.ofFinite G
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := G) 2
      (by rw [← Nat.card_eq_fintype_card, ← hmul]; omega)
    have hx2 : x^2 = 1 := hx ▸ pow_orderOf_eq_one x
    have hxN : x ∈ N := by
      apply Subgroup.mem_normalizer_iff.mpr
      intro y
      rw [hc x hx2 y, mul_inv_cancel_right]
    have hx' := orderOf_dvd_natCard (⟨x,hxN⟩ : N)
    rw [Subgroup.orderOf_mk, hx] at hx'
    omega
  exact (Nat.card_eq_one_iff_unique.mp (P.card_eq_index_normalizer.trans hne)).1

/-- A unique Sylow subgroup is characterized by 3-power order, so its
inverse image in K is normal even in the ambient group. -/
private lemma prime_to_three_quotient {G : Type*} [Group G] (K H : Subgroup G)
    [K.Normal] [H.Normal] (hK : K.index = 2)
    [Finite (K ⧸ H.comap K.subtype)] [Subsingleton (Sylow 3 (K ⧸ H.comap K.subtype))] :
    ∃ (J : Subgroup G) (a n : ℕ), J.Normal ∧ H ⊓ K ≤ J ∧ J.index = a * 2 ∧
      ¬3 ∣ J.index ∧ (H.comap K.subtype).index = 3^n * a := by
  let N := H.comap K.subtype
  let P : Sylow 3 (K ⧸ N) := Classical.choice Sylow.nonempty
  let S : Subgroup (K ⧸ N) := P
  letI : S.Normal := P.normal_of_subsingleton
  have he (x : K ⧸ N) : x ∈ S ↔ ∃ n : ℕ, x ^ 3^n = 1 := by
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := P.isPGroup' ⟨x,hx⟩
      exact ⟨n, congrArg Subtype.val hn⟩
    · rintro ⟨n, hn⟩
      let q := QuotientGroup.mk' S
      have hc : Nat.Coprime S.index (3^n) := Nat.prime_three.coprime_pow_of_not_dvd P.not_dvd_index
      have h : q x = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc
        (orderOf_dvd_natCard (q x)) (orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hn, map_one])))
      exact (QuotientGroup.eq_one_iff x).mp h
  let D := S.comap (QuotientGroup.mk' N)
  let J := D.map K.subtype
  have hm (x : G) : x ∈ J ↔ x ∈ K ∧ ∃ n : ℕ, x ^ 3^n ∈ H := by
    have hd (y : K) : y ∈ D ↔ ∃ n : ℕ, y.val ^ 3^n ∈ H := by
      rw [show D = S.comap (QuotientGroup.mk' N) from rfl, Subgroup.mem_comap, he]
      apply exists_congr
      intro n
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      rfl
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, (hd y).mp hy⟩
    · rintro ⟨hk, hx⟩
      exact ⟨⟨x,hk⟩, (hd _).mpr hx, rfl⟩
  obtain ⟨n, hn⟩ := P.isPGroup'.exists_card_eq
  have hi : J.index = S.index * 2 := by
    rw [Subgroup.index_map_subtype, hK, show D.index = S.index from
      S.index_comap_of_surjective (QuotientGroup.mk'_surjective N)]
  refine ⟨J, S.index, n, ⟨?_⟩, ?_, hi, ?_, ?_⟩
  · intro x hx g
    obtain ⟨hk,m,hh⟩ := (hm x).mp hx
    apply (hm _).mpr
    refine ⟨(inferInstance : K.Normal).conj_mem _ hk g, m, ?_⟩
    rw [conj_pow]
    exact (inferInstance : H.Normal).conj_mem _ hh g
  · intro x hx
    exact (hm x).mpr ⟨hx.2, 0, H.pow_mem hx.1 _⟩
  · rw [hi, Nat.prime_three.dvd_mul]
    exact not_or.mpr ⟨P.not_dvd_index, by decide⟩
  · rw [← hn]
    exact S.card_mul_index.symm

private lemma cube_of_trace {k W : Type*} [Field k] [CharP k 3] [AddCommGroup W]
    [Module k W] [Module.Finite k W] (hW : Module.rank k W = 2)
    (A : Module.End k W) (hd : LinearMap.det A = 1)
    (ht : LinearMap.trace k W A = 1 + 1) :
    A ^ 3 = 1 := by
  let b := Module.finBasisOfFinrankEq k W
    (show Module.finrank k W = 2 by
      apply Module.finrank_eq_of_rank_eq
      simpa using hW)
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace_fin_two] at ht
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two] at hd
  have hn : (A - 1) ^ 2 = 0 := by
    apply (LinearMap.toMatrix b b).injective
    rw [pow_two, LinearMap.toMatrix_mul, map_sub, LinearMap.toMatrix_one, map_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination LinearMap.toMatrix b b A 0 0 * ht - hd
    · linear_combination LinearMap.toMatrix b b A 0 1 * ht
    · linear_combination LinearMap.toMatrix b b A 1 0 * ht
    · linear_combination LinearMap.toMatrix b b A 1 1 * ht - hd
  have he : A ^ 3 = (A + 1 + 1) * (A - 1) ^ 2 + (3 : ℕ) • (A - 1) + 1 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]
    noncomm_ring
  rw [he, hn, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k 3, zero_smul,
    mul_zero, add_zero, zero_add]

/-- In characteristic three the trace detects the elements of 3-power order
in a determinant-one group of rank two. -/
private lemma trace_of_cube {k W : Type*} [Field k] [CharP k 3] [AddCommGroup W]
    [Module k W] [Module.Finite k W] (hW : Module.rank k W = 2)
    (A : Module.End k W) (hd : LinearMap.det A = 1) (h : A^3 = 1) :
    LinearMap.trace k W A = 1 + 1 := by
  have hh : (A - 1)^3 = A^3 - 1 - (3 : ℕ) • (A^2 - A) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]
    noncomm_ring
  rw [h, sub_self, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k 3, zero_smul, sub_zero] at hh
  let b := Module.finBasisOfFinrankEq k W (show Module.finrank k W = 2 by
    apply Module.finrank_eq_of_rank_eq
    simpa using hW)
  have hz : LinearMap.det (A - 1) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 3)
    rw [← map_pow, hh, LinearMap.det_zero' b]
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace_fin_two]
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two] at hz hd
  simp [map_sub, LinearMap.toMatrix_one] at hz
  linear_combination hd - hz

private lemma three_cubes {G k W : Type*} [Group G] [Field k] [CharP k 3] [AddCommGroup W]
    [Module k W] [Module.Finite k W] (hW : Module.rank k W = 2)
    (ψ : G →* Module.End k W) (hinj : Function.Injective ψ)
    (hd : ∀ x, LinearMap.det (ψ x) = 1)
    (x y : G) (h1 : y^3 = 1) (h2 : (x*y)^3 = 1) (h3 : (x⁻¹*y)^3 = 1) : x^3 = 1 := by
  have tr (z : G) (hz : z^3 = 1) : LinearMap.trace k W (ψ z) = 1 + 1 :=
    trace_of_cube hW _ (hd z) (by rw [← map_pow, hz, map_one])
  let b := Module.finBasisOfFinrankEq k W (show Module.finrank k W = 2 by
    apply Module.finrank_eq_of_rank_eq
    simpa using hW)
  let M := LinearMap.toMatrix b b (ψ x)
  have hM : LinearMap.toMatrix b b (ψ x⁻¹) = M.adjugate := by
    have h : M * M.adjugate = 1 := by
      rw [Matrix.mul_adjugate, show M.det = 1 from (LinearMap.det_toMatrix b _).trans (hd x),
        one_smul]
    calc
      _ = LinearMap.toMatrix b b (ψ x⁻¹) * (M * M.adjugate) := by rw [h, mul_one]
      _ = M.adjugate := by
        unfold M
        rw [← mul_assoc, ← LinearMap.toMatrix_mul, ← map_mul, inv_mul_cancel,
          map_one, LinearMap.toMatrix_one, one_mul]
  have he : ψ x + ψ x⁻¹ = LinearMap.trace k W (ψ x) • (1 : Module.End k W) := by
    apply (LinearMap.toMatrix b b).injective
    rw [map_add, hM, Matrix.adjugate_fin_two, map_smul, LinearMap.toMatrix_one,
      LinearMap.trace_eq_matrix_trace k b, Matrix.trace_fin_two]
    unfold M
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  have ht := congrArg (fun U : Module.End k W ↦ LinearMap.trace k W (U * ψ y)) he
  rw [add_mul, map_add, ← map_mul, ← map_mul, tr _ h2, tr _ h3, smul_mul_assoc, one_mul,
    map_smul, smul_eq_mul, tr _ h1] at ht
  apply hinj
  rw [map_pow, map_one]
  apply cube_of_trace hW _ (hd x)
  have h3' := CharP.cast_eq_zero k 3
  linear_combination ht + (LinearMap.trace k W (ψ x) - 2) * h3'

/-- If the order is three times a larger prime, the subgroup of that prime
order is normal. Unless the group is cyclic, every element outside it has
cube one, contradicting the trace identity. -/
private lemma prime_product_sylow {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (hcard : Nat.card G = 3*p)
    (hc : ∀ x y : G, y^3 = 1 → (x*y)^3 = 1 → (x⁻¹*y)^3 = 1 → x^3 = 1) :
    Subsingleton (Sylow 3 G) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI := Fintype.ofFinite G
  by_cases hcyc : IsCyclic G
  · letI := IsCyclic.isMulCommutative (α := G)
    let P : Sylow 3 G := Classical.choice Sylow.nonempty
    letI := P.unique_of_normal (Subgroup.normal_of_isMulCommutative _)
    infer_instance
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := G) p
    (by rw [← Nat.card_eq_fintype_card, hcard]; exact dvd_mul_left _ _)
  let N := Subgroup.zpowers x
  have hn : Nat.card N = p := (Nat.card_zpowers _).trans hx
  have hindex : N.index = 3 := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [mul_comm p 3, ← hcard, ← hn]
    exact N.card_mul_index
  have hP : IsPGroup p N := IsPGroup.of_card (n := 1) (by simpa using hn)
  obtain ⟨P, hle⟩ := hP.exists_le_sylow
  have hsub : Subsingleton (Sylow p G) := by
    have hd := P.card_dvd_index.trans (Subgroup.index_dvd_of_le hle)
    rw [hindex] at hd
    have he := card_sylow_modEq_one p G
    have he' : Nat.card (Sylow p G) ≤ 3 := Nat.le_of_dvd (by decide) hd
    rw [Nat.ModEq, Nat.mod_eq_of_lt (he'.trans_lt hp3), Nat.mod_eq_of_lt (by omega : 1 < p)] at he
    exact (Nat.card_eq_one_iff_unique.mp he).1
  have hi : (P : Subgroup G).index = 3 := by
    have hdiv := Subgroup.index_dvd_of_le hle
    rw [hindex] at hdiv
    rcases (Nat.dvd_prime Nat.prime_three).mp hdiv with h | h
    · obtain ⟨n, hk⟩ := P.isPGroup'.exists_card_eq
      have hmul := (P : Subgroup G).card_mul_index
      rw [h, mul_one, hk, hcard] at hmul
      have h3 : 3 ∣ p^n := by rw [hmul]; exact dvd_mul_right _ _
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.prime_three.dvd_of_dvd_pow h3)
      omega
    · omega
  let S : Subgroup G := P
  letI : S.Normal := P.normal_of_subsingleton
  have hcube (u : G) (hu : u ∉ S) : u^3 = 1 := by
    have hd := orderOf_dvd_natCard u
    rw [hcard] at hd
    obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp hd
    rcases (Nat.dvd_prime hp).mp hb with rfl | hb
    · rw [← orderOf_dvd_iff_pow_eq_one, ← hab, mul_one]
      exact ha
    subst b
    rcases (Nat.dvd_prime Nat.prime_three).mp ha with rfl | rfl
    · rw [one_mul] at hab
      have h1 : u^p = 1 := hab.symm ▸ pow_orderOf_eq_one u
      have h2 := S.pow_index_mem u
      rw [show S.index = 3 from hi] at h2
      have hd' : orderOf (QuotientGroup.mk' S u) ∣ 3 := orderOf_dvd_of_pow_eq_one (by
        rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact h2)
      have hc' := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
      exact (hu ((QuotientGroup.eq_one_iff u).mp (orderOf_eq_one_iff.mp
        (Nat.eq_one_of_dvd_coprimes hc' hd' (orderOf_dvd_of_pow_eq_one
          (by change (QuotientGroup.mk' S u)^p = 1; rw [← map_pow, h1, map_one])))))).elim
    · exact (hcyc (isCyclic_of_orderOf_eq_card u (hab.symm.trans hcard.symm))).elim
  obtain ⟨y, hy⟩ : ∃ y : G, y ∉ S := by
    by_contra! he
    have ht : S = ⊤ := top_unique fun g _ ↦ he g
    change S.index = 3 at hi
    rw [ht, Subgroup.index_top] at hi
    contradiction
  have hxn : x ∈ S := hle (Subgroup.mem_zpowers _)
  have hx3 := hc x y (hcube _ hy)
    (hcube _ (fun h ↦ hy ((S.mul_mem_cancel_left hxn).mp h)))
    (hcube _ (fun h ↦ hy ((S.mul_mem_cancel_left (S.inv_mem hxn)).mp h)))
  have hd := orderOf_dvd_of_pow_eq_one hx3
  rw [hx] at hd
  exact (hp3.not_ge (Nat.le_of_dvd (by decide) hd)).elim

private lemma quotient_involutions {G : Type*} [Group G] {H : Subgroup G} [H.Normal]
    {k W : Type*} [Field k] [CharP k 3] [AddCommGroup W] [Module k W]
    [Module.Finite k W] (hW : Module.rank k W = 2)
    (φ : G →* Module.End k W) (hker : ∀ g, g ∈ H ↔ φ g = 1)
    (hd : ∀ g, LinearMap.det (φ g) = 1) :
    (∀ x : G ⧸ H, x^2 = 1 → ∀ y, x*y = y*x) ∧
    (∀ x y : G ⧸ H, y^3 = 1 → (x*y)^3 = 1 → (x⁻¹*y)^3 = 1 → x^3 = 1) := by
  let ψ := QuotientGroup.lift H φ (show H ≤ φ.ker from fun g h ↦ (hker g).mp h)
  have hinj : Function.Injective ψ := by
    intro a b he
    have h : ψ (a * b⁻¹) = 1 := by rw [map_mul, he, ← map_mul, mul_inv_cancel, map_one]
    apply mul_inv_eq_one.mp
    revert h
    generalize a * b⁻¹ = w
    induction w using QuotientGroup.induction_on with
    | _ g => exact fun hg ↦ (QuotientGroup.eq_one_iff g).mpr ((hker g).mpr hg)
  have hdet (x) : LinearMap.det (ψ x) = 1 := by
    induction x using QuotientGroup.induction_on with
    | _ g => exact hd g
  refine ⟨?_, three_cubes hW ψ hinj hdet⟩
  intro x hx y
  apply hinj
  rw [map_mul, map_mul]
  exact involution_commutes hW _ (by rw [← map_pow, hx, map_one]) (hdet x) _

/-- Rank two, determinant one and a trivial quotient force exponent dividing three
in characteristic three. -/
private lemma cube_one {k W : Type*} [Field k] [CharP k 3] [AddCommGroup W]
    [Module k W] [Module.Finite k W] (hW : Module.rank k W = 2)
    (A : Module.End k W) (hd : LinearMap.det A = 1)
    (π : W →ₗ[k] k) (hp : Function.Surjective π) (hi : ∀ x, π (A x) = π x) :
    A ^ 3 = 1 := by
  let q := Ideal.Quotient.mkₐ k (⊥ : Ideal k)
  have ht := trace_mod_of_invariant_quotient hW A ⊥ (q.toLinearMap.comp π)
    ((show Function.Surjective q from Ideal.Quotient.mk_surjective).comp hp)
    (fun x ↦ congrArg q (hi x))
  rw [Ideal.mem_bot, sub_eq_zero, hd] at ht
  exact cube_of_trace hW A hd ht

section Determinant
variable {k V : Type*} [Field k] [Finite k] [Algebra ℤ_[3] k]
  [TopologicalSpace k] [DiscreteTopology k] [AddCommGroup V] [Module k V]
  [Module.Finite k V] [Module.Free k V] {hV : Module.rank k V = 2} {ρ : GaloisRep ℚ k V}

private lemma det_mod_three [Algebra (ZMod 3) k]
    (hρ : IsHardlyRamified (show Odd 3 by decide) hV ρ) (g : Γ ℚ) :
    ρ.det g = algebraMap (ZMod 3) k (cycloModThree g) := by
  rw [hρ.det]
  let z := (cyclotomicCharacter (AlgebraicClosure ℚ) 3 g.toRingEquiv).val
  let a := (PadicInt.toZMod z).val
  have ha : z - a ∈ RingHom.ker PadicInt.toZMod := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  have he : RingHom.ker PadicInt.toZMod = RingHom.ker (algebraMap ℤ_[3] k) := by
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, coeff_ker]
    norm_num
  rw [he, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at ha
  change algebraMap ℤ_[3] k z = algebraMap (ZMod 3) k (PadicInt.toZMod z)
  rw [ha, ← map_natCast (algebraMap (ZMod 3) k), ZMod.natCast_zmod_val]

/-- The mod-three cyclotomic kernel is the determinant-one subgroup. -/
private lemma det_iff [CharP k 3] (hρ : IsHardlyRamified (show Odd 3 by decide) hV ρ)
    (g : Γ ℚ) : ρ.det g = 1 ↔ g ∈ cycloUnitsThree.ker := by
  letI : Algebra (ZMod 3) k := (ZMod.castHom (dvd_refl 3) k).toAlgebra
  rw [det_mod_three hρ, ← map_one (algebraMap (ZMod 3) k),
    (algebraMap (ZMod 3) k).injective.eq_iff, MonoidHom.mem_ker, Units.ext_iff]
  rfl

private lemma det_on_kernel [CharP k 3] (hρ : IsHardlyRamified (show Odd 3 by decide) hV ρ)
    (g : Γ ℚ) (hg : g ∈ cycloUnitsThree.ker) : LinearMap.det (ρ g) = 1 :=
  (det_iff hρ g).mpr hg

private lemma kernel_le_cyclo [CharP k 3] (hρ : IsHardlyRamified (show Odd 3 by decide) hV ρ) :
    ρ.ker ≤ cycloUnitsThree.ker := by
  intro g hg
  apply (det_iff hρ g).mp
  change LinearMap.det (ρ g) = 1
  rw [show ρ g = 1 from hg, map_one]

end Determinant

private lemma inertia_two_cube {k W : Type*} [Field k] [Finite k] [CharP k 3]
    [Algebra ℤ_[3] k] [TopologicalSpace k] [DiscreteTopology k] [AddCommGroup W]
    [Module k W] [Module.Finite k W] [Module.Free k W] {hW : Module.rank k W = 2}
    {τ : GaloisRep ℚ k W} (ht : IsHardlyRamified (show Odd 3 by decide) hW τ) :
    ∀ g ∈ twoInertiaOnKernel, g ^ 3 ∈ τ.ker := by
  rintro _ ⟨hg, σ, hσ, rfl⟩
  let g := Field.absoluteGaloisGroup.map (algebraMap ℚ ℚ_[2]) σ
  obtain ⟨π, hπ, δ, hδ⟩ := ht.isTameAtTwo
  change τ (g ^ 3) = 1
  rw [map_pow]
  refine cube_one hW _ (det_on_kernel ht g hg) π hπ ?_
  intro x
  obtain ⟨h, hu, _⟩ := hδ σ x
  have he : δ σ = 1 := hu hσ
  rw [he] at h
  exact h

private lemma locally_constant {k V : Type*} [Field k] [TopologicalSpace k]
    [DiscreteTopology k] [AddCommGroup V] [Module k V] (ρ : GaloisRep ℚ k V) :
    IsLocallyConstant (fun g ↦ ρ g) := by
  letI := moduleTopology k (Module.End k V)
  haveI : DiscreteTopology (Module.End k V) := by
    constructor
    apply le_bot_iff.mp
    letI : TopologicalSpace (Module.End k V) := ⊥
    haveI : DiscreteTopology (Module.End k V) := ⟨rfl⟩
    haveI : ContinuousSMul k (Module.End k V) := ⟨continuous_of_discreteTopology⟩
    haveI : ContinuousAdd (Module.End k V) := ⟨continuous_of_discreteTopology⟩
    exact moduleTopology_le k _
  exact (IsLocallyConstant.iff_continuous _).mpr ρ.continuous_toFun

private lemma residual_kernel_open {k V : Type*} [Field k] [TopologicalSpace k]
    [DiscreteTopology k] [AddCommGroup V] [Module k V] (ρ : GaloisRep ℚ k V) :
    IsOpen (ρ.ker : Set (Γ ℚ)) := (locally_constant ρ).isOpen_fiber 1

local notation "v₃" => Nat.prime_three.toHeightOneSpectrumRingOfIntegersRat

/-- At the zero ideal, the tensor reduction is already the given representation. -/
private lemma model_at_three {k W : Type*} [Field k] [TopologicalSpace k]
    [DiscreteTopology k] [AddCommGroup W] [Module k W] [Module.Finite k W]
    (τ : GaloisRep ℚ k W) (h : τ.IsFlatAt v₃) : τ.HasFlatProlongationAt v₃ := by
  let J : Ideal k := ⊥
  let q := TensorProduct.mk k (k ⧸ J) W 1
  have hq : Function.Surjective q :=
    TensorProduct.mk_surjective k W (k ⧸ J) Ideal.Quotient.mk_surjective
  refine flat_of_same_kernel τ _ τ q.toAddMonoidHom (AddMonoidHom.id W)
    hq Function.surjective_id ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (h.cond J (isOpen_discrete _))
  intro x
  change (1 : k ⧸ J) ⊗ₜ[k] x = 0 ↔ x = 0
  exact ⟨one_tmul_ne, fun h ↦ by rw [h, TensorProduct.tmul_zero]⟩

section InvariantLine
open scoped Classical
open Module
variable {G k W : Type*} [Group G] [Field k] [CharP k 3] [AddCommGroup W]
  [Module k W] [Module.Finite k W]

private lemma line_sylow (hW : Module.rank k W = 2) (φ : G →* Module.End k W)
    (hin : ∀ g, φ g = 1 → g = 1) (hd : ∀ g, LinearMap.det (φ g) = 1)
    (v : W) (hv : v ≠ 0) (hf : ∀ g, ∃ c : k, φ g v = c • v) :
    Subsingleton (Sylow 3 G) := by
  let S : Subgroup G :=
    { carrier := {g | φ g v = v}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change φ a v = v at ha
        change φ b v = v at hb
        change φ (a*b) v = v
        rw [map_mul, End.mul_apply, hb, ha]
      inv_mem' := by
        intro a ha
        change φ a v = v at ha
        change φ a⁻¹ v = v
        exact (congrArg (φ a⁻¹) ha).symm.trans (by
          rw [← End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl) }
  have hp : IsPGroup 3 S := by
    intro g
    refine ⟨1, Subtype.ext ?_⟩
    change g.val ^ 3 = 1
    apply hin
    rw [map_pow]
    apply cube_of_trace hW _ (hd _)
    let b := Module.finBasisOfFinrankEq k W (show Module.finrank k W = 2 by
      apply Module.finrank_eq_of_rank_eq; simpa using hW)
    have hz : LinearMap.det (φ g.val - 1) = 0 := by
      by_contra h
      apply hv
      apply (LinearMap.equivOfDetNeZero _ h).injective
      change (φ g.val - 1) v = (φ g.val - 1) 0
      rw [map_zero, LinearMap.sub_apply, show φ g.val v = v from g.property]
      exact sub_self _
    have hh := hd g.val
    rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace_fin_two]
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two] at hz hh
    simp [map_sub, LinearMap.toMatrix_one] at hz
    linear_combination hh - hz
  have hS (P : Sylow 3 G) : S = P := by
    apply P.is_maximal' hp
    intro g hg
    obtain ⟨n, hn⟩ := P.isPGroup' ⟨g,hg⟩
    have hg' : g^(3^n) = 1 := congrArg Subtype.val hn
    obtain ⟨c,hc⟩ := hf g
    have ha (m : ℕ) : φ (g^m) v = c^m • v := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, map_mul, End.mul_apply, hc, map_smul, ih, smul_smul, pow_succ']
    have he := ha (3^n)
    rw [hg', map_one, End.one_apply] at he
    have hu : c^(3^n) = 1 := by
      apply sub_eq_zero.mp
      exact (smul_eq_zero.mp (by rw [sub_smul, one_smul, ← he, sub_self] :
        (c^(3^n)-1) • v = 0)).resolve_right hv
    have hc' : c = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 3^n) (by
      rw [sub_pow_char_pow _ _ _ (p := 3), hu, one_pow, sub_self]))
    change φ g v = v
    rw [hc, hc', one_smul]
  exact ⟨fun P Q ↦ Sylow.ext ((hS P).symm.trans (hS Q))⟩

omit [CharP k 3] in
private lemma fixed_multiple (hW : Module.rank k W = 2) {A : End k W}
    (ha : A ≠ 1) {v w : W} (hv : v ≠ 0) (h : A v = v) (h' : A w = w) :
    ∃ c : k, w = c • v := by
  let U := LinearMap.ker (A - 1)
  have hu : U < ⊤ := lt_top_iff_ne_top.mpr (fun he ↦ ha (sub_eq_zero.mp (LinearMap.ker_eq_top.mp he)))
  have hd := Submodule.finrank_lt_finrank_of_lt hu
  rw [finrank_top, show finrank k W = 2 by
    apply Module.finrank_eq_of_rank_eq; simpa using hW] at hd
  have heq : Submodule.span k {v} = U := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_singleton_le_iff_mem]
      simp [U,h]
    rw [finrank_span_singleton hv]
    omega
  have hm : w ∈ Submodule.span k {v} := by rw [heq]; simp [U,h']
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  exact ⟨c,hc.symm⟩

/-- The orbit count gives another fixed point besides zero. -/
private lemma pgroup_fixed {S : Type*} [Group S] [Finite k]
    (hW : Module.rank k W = 2) (hp : IsPGroup 3 S) (ψ : S →* End k W) :
    ∃ v : W, v ≠ 0 ∧ ∀ s : S, ψ s v = v := by
  let b := Module.finBasisOfFinrankEq k W (show Module.finrank k W = 2 by
    apply Module.finrank_eq_of_rank_eq; simpa using hW)
  letI : Finite W := Finite.of_injective b.equivFun b.equivFun.injective
  letI : MulAction S W :=
    { smul := fun g w ↦ ψ g w
      one_smul := fun w ↦ by change ψ 1 w = w; rw [map_one]; rfl
      mul_smul := fun g h w ↦ by change ψ (g*h) w = ψ g (ψ h w); rw [map_mul]; rfl }
  have hdiv : 3 ∣ Nat.card W := by
    have hz : (3 : ℕ) • b 0 = 0 := by
      rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k 3, zero_smul]
    rw [← addOrderOf_eq_prime hz (b.ne_zero 0)]
    exact addOrderOf_dvd_natCard _
  have h0 : (0 : W) ∈ MulAction.fixedPoints S W :=
    MulAction.mem_fixedPoints.mpr fun g ↦ map_zero (ψ g)
  obtain ⟨v,hv,hne⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point W hdiv h0
  exact ⟨v, hne.symm, MulAction.mem_fixedPoints.mp hv⟩

/-- A wild subgroup fixes a vector. Distinct translates of its line have
disjoint nonidentity wild stabilizers, by the two-dimensional hypothesis. -/
private lemma wild_card [Finite G] [Finite k] (hW : Module.rank k W = 2)
    (φ : G →* End k W) (hin : ∀ g, φ g = 1 → g = 1)
    (hirr : ¬∃ v : W, v ≠ 0 ∧ ∀ g, ∃ c : k, φ g v = c • v)
    (H : Subgroup G) (S : Subgroup H) (hp : IsPGroup 3 S)
    (hs : ∀ g : H, (∃ n : ℕ, g^(3^n) = 1) → g ∈ S) : Nat.card S ≤ H.index := by
  obtain ⟨v, hv, fixed⟩ := pgroup_fixed hW hp (φ.comp (H.subtype.comp S.subtype))
  change ∀ s : S, φ s.val.val v = v at fixed
  obtain ⟨g,hg⟩ := not_forall.mp (show ¬∀ g, ∃ c : k, φ g v = c • v from
    fun h ↦ hirr ⟨v,hv,h⟩)
  apply Nat.card_le_card_of_injective (fun s : S ↦ (↑(s.val.val*g) : G ⧸ H))
  intro a b he
  have h := QuotientGroup.eq.mp he
  rw [mul_inv_rev, mul_assoc, ← mul_assoc a.val.val⁻¹] at h
  let x := a⁻¹*b
  let y : H := ⟨g⁻¹*(x.val.val*g),h⟩
  have hy : y ∈ S := by
    apply hs
    obtain ⟨n,hn⟩ := hp x
    refine ⟨n, Subtype.ext ?_⟩
    change (g⁻¹*(x.val.val*g))^(3^n) = 1
    rw [← mul_assoc, show g⁻¹*x.val.val*g = g⁻¹*x.val.val*(g⁻¹)⁻¹ by simp,
      conj_pow, show x.val.val^(3^n) = 1 from congrArg (fun s : S ↦ s.val.val) hn]
    simp
  have he' : φ x.val.val (φ g v) = φ g v := by
    rw [← End.mul_apply, ← map_mul, show x.val.val*g = g*y.val by simp [y], map_mul,
      End.mul_apply, fixed ⟨y,hy⟩]
  have hx : x.val.val = 1 := hin _ (by
    by_contra hn
    exact hg (fixed_multiple hW hn hv (fixed x) he'))
  exact inv_mul_eq_one.mp (show a⁻¹*b = 1 from Subtype.ext (Subtype.ext hx))
end InvariantLine

/-- The size comparison needed for the wild subgroup of inertia. -/
def WildSize (G : Type) [Group G] : Prop :=
  ∀ (H : Subgroup G) (S : Subgroup H), IsPGroup 3 S →
    (∀ g : H, (∃ n : ℕ, g^(3^n) = 1) → g ∈ S) → Nat.card S ≤ H.index

section AtField
private lemma wild_size_of_no_line {k W : Type*} [Finite k] [Field k] [CharP k 3] [TopologicalSpace k]
    [AddCommGroup W] [Module k W] [Module.Finite k W] (hW : Module.rank k W = 2)
    (τ : GaloisRep ℚ k W) (hirr : ¬∃ v : W, v ≠ 0 ∧ ∀ g : (Γ ℚ), ∃ c : k, τ g v = c • v)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (hL : L.fixingSubgroup = τ.ker) : WildSize (L ≃ₐ[ℚ] L) := by
  have normalClosure (F : Type) [Field F] : Normal F (AlgebraicClosure F) := inferInstance
  letI : Normal ℚ (AlgebraicClosure ℚ) := normalClosure ℚ
  let G := L ≃ₐ[ℚ] L
  let r : (Γ ℚ) →* G := AlgEquiv.restrictNormalHom L
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := L) (E := AlgebraicClosure ℚ)
  choose l hl using hr
  have hk (s : (Γ ℚ)) : r s = 1 ↔ τ s = 1 := by
    change _ ↔ s ∈ τ.ker
    rw [← hL]
    constructor
    · intro hh x
      have h := AlgEquiv.restrictNormal_commutes s L x
      change algebraMap L (AlgebraicClosure ℚ) (r s x) = _ at h
      rw [hh] at h
      exact h.symm
    · exact fun h ↦ AlgEquiv.ext fun x ↦ Subtype.ext
        ((AlgEquiv.restrictNormal_commutes s L x).trans (h x))
  have aux (a b : (Γ ℚ)) (he : r a = r b) : τ a = τ b := by
    have hh := (hk (b⁻¹*a)).mp (by rw [map_mul, map_inv, he, inv_mul_cancel])
    have hm := congrArg (fun u ↦ τ b * u) hh
    rwa [← map_mul, mul_inv_cancel_left, mul_one] at hm
  let φ : G →* Module.End k W :=
    { toFun := fun g ↦ τ (l g)
      map_one' := (hk _).mp (hl 1)
      map_mul' := fun g h ↦ (aux _ (l g*l h) (by rw [hl, map_mul, hl, hl])).trans (map_mul τ _ _) }
  refine wild_card hW φ (fun g h ↦ (hl g).symm.trans ((hk _).mpr h)) ?_
  rintro ⟨v,hv,h⟩
  apply hirr
  refine ⟨v,hv,fun g ↦ ?_⟩
  rw [aux g (l (r g)) (hl _).symm]
  exact h (r g)

private lemma quotient_line_sylow {G : Type*} [Group G] {H : Subgroup G} [H.Normal]
    {k W : Type*} [Field k] [CharP k 3] [AddCommGroup W] [Module k W]
    [Module.Finite k W] (hW : Module.rank k W = 2)
    (φ : G →* Module.End k W) (hker : ∀ g, g ∈ H ↔ φ g = 1)
    (hd : ∀ g, LinearMap.det (φ g) = 1)
    (v : W) (hv : v ≠ 0) (h : ∀ g, ∃ c : k, φ g v = c • v) :
    Subsingleton (Sylow 3 (G ⧸ H)) := by
  let ψ := QuotientGroup.lift H φ (show H ≤ φ.ker from fun g hg ↦ (hker g).mp hg)
  apply line_sylow hW ψ _ _ v hv
  · intro x
    induction x using QuotientGroup.induction_on with
    | _ g => exact h g
  · intro x
    induction x using QuotientGroup.induction_on with
    | _ g => exact fun hg ↦ (QuotientGroup.eq_one_iff g).mpr ((hker g).mpr hg)
  · intro x
    induction x using QuotientGroup.induction_on with
    | _ g => exact hd g
end AtField

/-- The stronger local estimate used with the packing bound. -/
def WildSaving : Prop :=
  ∀ {k : Type u} [Finite k] [Field k] [CharP k 3] [TopologicalSpace k]
    (W : Type v) [AddCommGroup W] [Module k W] [Module.Finite k W]
    (_hW : Module.rank k W = 2) {τ : GaloisRep ℚ k W},
    (¬∃ x : W, x ≠ 0 ∧ ∀ g : (Γ ℚ), ∃ c : k, τ g x = c • x) →
    τ.HasFlatProlongationAt v₃ →
    ∀ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [IsGalois ℚ L],
    L.fixingSubgroup = τ.ker →
    let d := Module.finrank ℚ L
    48 ≤ d → 2 ∣ d → 2 * (absDisc L).factorization 3 + 20 ≤ 3 * d

/-- The case without a stable line has the full ten-power saving. -/
def LargeResidualExclusion : Prop :=
  ∀ {k : Type u} [Finite k] [Field k] [CharP k 3] [Algebra ℤ_[3] k] [TopologicalSpace k]
    [DiscreteTopology k] (W : Type v) [AddCommGroup W] [Module k W]
    [Module.Finite k W] [Module.Free k W] (hW : Module.rank k W = 2)
    {τ : GaloisRep ℚ k W}, IsHardlyRamified (show Odd 3 by decide) hW τ →
    (¬∃ x : W, x ≠ 0 ∧ ∀ g : (Γ ℚ), ∃ c : k, τ g x = c • x) →
    let d := (τ.ker ⊓ cycloUnitsThree.ker).index
    48 ≤ d → 2 ∣ d → False

private lemma largeResidual_of_discriminants (ht : TameDiscriminant)
    (hl : DiscriminantLower) (hw : WildSaving.{u,v}) :
    LargeResidualExclusion.{u,v} := by
  intro k _ _ _ _ _ _ W _ _ _ _ hW τ hτ hirr
  rw [inf_eq_left.mpr (kernel_le_cyclo hτ)]
  let L := IntermediateField.fixedField τ.ker
  obtain ⟨hfin, hgal, hfix, heq⟩ := fixed_field_data τ.ker (residual_kernel_open τ) inferInstance
  intro d hd heven
  have hdeg : 48 ≤ Module.finrank ℚ L := heq ▸ hd
  have he : 2 ∣ Module.finrank ℚ L := heq ▸ heven
  have hd4 : 4 ≤ Module.finrank ℚ L := le_trans (by decide) hdeg
  have hr : RestrictedRamification L.fixingSubgroup := by
    erw [hfix]
    refine ⟨?_, tame_two τ.ker (inertia_two_cube hτ)⟩
    rintro p hp hp2 hp3 _ ⟨σ, hσ, rfl⟩
    have hu := hτ.isUnramified p hp ⟨hp2, hp3⟩
    have hx : τ.toLocal hp.toHeightOneSpectrumRingOfIntegersRat σ = 1 :=
      hu.localInertiaGroup_le hσ
    rw [toLocal_rat] at hx
    exact hx
  have hrest := no_other_primes ht L hd4 he hr
  have htwo := ht L hd4 he hr 2 Nat.prime_two 3 (by simp) (by decide) hr.2
  have hlow := (hl L hd4 he).2 hdeg
  have hpos : 0 < absDisc L := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, zero_mul, mul_zero] at hlow
    exact (by positivity : 0 < 33 ^ Module.finrank ℚ L).not_ge hlow
  have hthree := hw W hW hirr (model_at_three τ hτ.isFlat) L hfix hdeg he
  apply large_disc_contradiction (by omega) hlow
  have hu := disc_le_of_exponents (a := 2*Module.finrank ℚ L/3) (b := (absDisc L).factorization 3)
    hpos (by omega) le_rfl hrest
  refine (Nat.mul_le_mul_right (3^10) hu).trans ?_
  rw [mul_assoc, ← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- A unique Sylow subgroup yields a prime-to-three quotient. This handles
degrees below 42 and the trace argument handles six times a prime, including 42. -/
theorem residual_index_of_degree {k : Type u} [Finite k] [Field k] [CharP k 3]
    [Algebra ℤ_[3] k] [TopologicalSpace k] [DiscreteTopology k] {W : Type v}
    [AddCommGroup W] [Module k W] [Module.Finite k W] [Module.Free k W]
    {hW : Module.rank k W = 2} {τ : GaloisRep ℚ k W}
    (ht : IsHardlyRamified (show Odd 3 by decide) hW τ)
    (hb : SmallFieldBounds) (hm : LargeResidualExclusion.{u,v}) :
    ∃ n : ℕ, (τ.ker.comap cycloUnitsThree.ker.subtype).index = 3 ^ n := by
  let K := cycloUnitsThree.ker
  let H := τ.ker ⊓ K
  have ho : IsOpen (H : Set (Γ ℚ)) := (residual_kernel_open τ).inter cyclo_kernel_open
  obtain ⟨hfin, _, _, he⟩ := fixed_field_data H ho inferInstance
  have hp : 0 < H.index := by
    rw [he]
    exact Module.finrank_pos
  have hdeg : (τ.ker.comap K.subtype).index * 2 = H.index := by
    rw [← cyclo_kernel_index, ← Subgroup.index_map_subtype]
    exact congrArg Subgroup.index (τ.ker.subgroupOf_map_subtype K)
  have bound (J : Subgroup (Γ ℚ)) (hn : J.Normal) (hj : H ≤ J) (hd : 2 ∣ J.index)
      (h3 : ¬3 ∣ J.index) : J.index ≤ 2 := by
    apply (fixed_field_bounds hb J (Subgroup.isOpen_mono hj ho) hn).2 _ _ hd h3
    · rintro p hpr h2 h3' _ ⟨σ, hσ, rfl⟩
      apply hj
      refine ⟨?_, cyclo_inertia hpr h3' _ ⟨σ, hσ, rfl⟩⟩
      have hu := ht.isUnramified p hpr ⟨h2, h3'⟩
      have hx : τ.toLocal hpr.toHeightOneSpectrumRingOfIntegersRat σ = 1 :=
        hu.localInertiaGroup_le hσ
      rw [toLocal_rat] at hx
      exact hx
    · intro g hg
      exact hj ⟨inertia_two_cube ht g hg, K.pow_mem hg.1 _⟩
  by_cases h3 : 3 ∣ H.index
  · have hd6 : 6 ∣ H.index := by omega
    let N := τ.ker.comap K.subtype
    have hN : 0 < Nat.card (K ⧸ N) := by
      change 0 < (τ.ker.comap K.subtype).index
      omega
    letI : Finite (K ⧸ N) := Nat.finite_of_card_ne_zero hN.ne'
    let φ : K →* Module.End k W :=
      { toFun := fun g ↦ τ g.val
        map_one' := map_one τ
        map_mul' := fun g h ↦ map_mul τ g.val h.val }
    have hc := quotient_involutions (H := N) hW φ (fun _ ↦ Iff.rfl)
      (fun g ↦ det_on_kernel ht g.val g.property)
    letI : Subsingleton (Sylow 3 (K ⧸ N)) := by
      by_cases hlt : H.index < 42
      · exact unique_sylow_three hc.1 (by
          change (τ.ker.comap K.subtype).index < 21
          omega)
      by_cases hline : ∃ x : W, x ≠ 0 ∧ ∀ g : (Γ ℚ), ∃ c : k, τ g x = c • x
      · obtain ⟨x,hx,h⟩ := hline
        exact quotient_line_sylow (H := N) hW φ (fun _ ↦ Iff.rfl)
          (fun g ↦ det_on_kernel ht g.val g.property) x hx (fun g ↦ h g.val)
      have hex : ¬∀ p : ℕ, p.Prime → 3 < p → H.index ≠ 6*p := by
        intro h
        have := h 7 Nat.prime_seven (by decide)
        exact hm W hW ht hline (show 48 ≤ H.index by omega) (show 2 ∣ H.index by omega)
      push Not at hex
      obtain ⟨p, hpr, hp3, heq⟩ := hex
      exact prime_product_sylow hpr hp3 (by
        change (τ.ker.comap K.subtype).index = 3*p
        omega) hc.2
    obtain ⟨J, a, n, hn, hj, hi, h3', he'⟩ :=
      prime_to_three_quotient K τ.ker cyclo_kernel_index
    have hJ := bound J hn hj (by omega) h3'
    have ha : a = 1 := by
      by_cases hzero : a = 0
      · rw [hzero, mul_zero] at he'
        omega
      omega
    exact ⟨n, he'.trans (by rw [ha, mul_one])⟩
  · have := bound H inferInstance le_rfl (by omega) h3
    exact ⟨0, show (τ.ker.comap K.subtype).index = 1 by omega⟩

end Residual

section Coordinates
open TensorProduct

variable {T W B : Type*} [AddCommGroup W] [CommRing B]

/-- An integral expansion of translation, furnished by the coproduct. -/
private def Expansion (e : W → T → B) : Prop :=
  ∀ a, ∃ s : Finset (T × T), ∀ x y, e (x+y) a = ∑ z ∈ s, e x z.1 * e y z.2

end Coordinates

/-! ### A polynomial separation bound for points killed by three -/

section Cubic
open IsLocalRing Polynomial
open scoped Classical
variable {T W B : Type*} [AddCommGroup W] [CommRing B]

private noncomputable def pairSum (s : T → Finset (T × T)) (d : T → B) (a : T) : B :=
  ∑ z ∈ s a, d z.1 * d z.2

private noncomputable def tripleSum (s : T → Finset (T × T)) (d : T → B) (a : T) : B :=
  ∑ z ∈ s a, d z.1 * pairSum s d z.2

/-- The identity (1+D)^3 = 1 in the convolution algebra of evaluations. -/
private lemma cubic_identity (e : W → T → B) (s : T → Finset (T × T))
    (hs : ∀ a x y, e (x+y) a = ∑ z ∈ s a, e x z.1 * e y z.2)
    (x : W) (hx : (3 : ℕ) • x = 0) (a : T) :
    let d := fun b ↦ e x b - e 0 b
    3*d a + 3*pairSum s d a + tripleSum s d a = 0 := by
  intro d
  have step (y z : W) (b : T) :
      ∑ u ∈ s b, d u.1 * (e y u.2 - e z u.2) =
        e (x+y) b - e y b - (e (x+z) b - e z b) := by
    have h (t : W) : ∑ u ∈ s b, d u.1 * e t u.2 = e (x+t) b - e t b := by
      simp only [d, sub_mul, Finset.sum_sub_distrib, ← hs, zero_add]
    simp only [mul_sub, Finset.sum_sub_distrib, h]
  have sq (b : T) : pairSum s d b = e (x+x) b - e x b - (e x b - e 0 b) := by
    simpa only [pairSum, d, add_zero] using step x 0 b
  have tc : tripleSum s d a =
      (e (x+(x+x)) a - e (x+x) a - (e (x+x) a - e x a)) - pairSum s d a := by
    unfold tripleSum
    simp_rw [sq, mul_sub, Finset.sum_sub_distrib]
    simp only [d, sub_mul, Finset.sum_sub_distrib, ← hs, zero_add, add_zero]
  have h : x + (x+x) = 0 := by simpa [succ_nsmul'] using hx
  rw [tc, sq, h]
  dsimp only [d]
  ring

private lemma degree_gain [IsDomain B] (J : Ideal B) (hJ : ∀ x ∈ J, ∀ y ∈ J, ∀ z ∈ J,
      x*y*z ∈ Ideal.span {(3 : B)} * J)
    (s : T → Finset (T × T)) (D : T → B[X]) (h0 : ∀ a, (D a).coeff 0 = 0)
    (h3 : (3 : B) ≠ 0)
    (h : ∀ a, 3*D a + 3*pairSum s D a + tripleSum s D a ∈
      (Ideal.span {(3 : B)} * J).map C) :
    ∀ n a, (D a).coeff n ∈ J := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a
    have cross (b c : T) (i j : ℕ) (hij : i+j ≤ n) :
        (D b).coeff i * (D c).coeff j ∈ J := by
      by_cases hj : j = 0
      · simp [hj, h0]
      exact Ideal.mul_mem_right _ _ (ih i (by omega) b)
    have pair : (pairSum s D a).coeff n ∈ J := by
      rw [pairSum, finsetSum_coeff]
      refine Ideal.sum_mem _ fun z _ ↦ ?_
      rw [coeff_mul]
      exact Ideal.sum_mem _ fun w hw ↦ cross _ _ _ _ (Finset.mem_antidiagonal.mp hw).le
    have trip : (tripleSum s D a).coeff n ∈ Ideal.span {(3 : B)} * J := by
      rw [tripleSum, finsetSum_coeff]
      refine Ideal.sum_mem _ fun z _ ↦ ?_
      rw [coeff_mul]
      refine Ideal.sum_mem _ fun w hw ↦ ?_
      rw [pairSum, finsetSum_coeff, Finset.mul_sum]
      refine Ideal.sum_mem _ fun t _ ↦ ?_
      rw [coeff_mul, Finset.mul_sum]
      refine Ideal.sum_mem _ fun u hu ↦ ?_
      have hw' := Finset.mem_antidiagonal.mp hw
      have hu' := Finset.mem_antidiagonal.mp hu
      by_cases hw0 : w.1 = 0
      · simp [hw0, h0]
      by_cases hu0 : u.1 = 0
      · simp [hu0, h0]
      rw [← mul_assoc]
      exact hJ _ (ih _ (by omega) _) _ (ih _ (by omega) _) _ (ih _ (by omega) _)
    have hh := (Ideal.mem_map_C_iff.mp (h a)) n
    rw [show (3 : B[X]) = C 3 by rw [map_ofNat], coeff_add, coeff_add, coeff_C_mul, coeff_C_mul] at hh
    have hu := sub_mem (sub_mem hh trip) (Ideal.mem_span_singleton_mul.mpr ⟨_, pair, rfl⟩)
    rw [add_sub_cancel_right, add_sub_cancel_right, Ideal.mem_span_singleton_mul] at hu
    obtain ⟨x, hx, he⟩ := hu
    exact (mul_left_cancel₀ h3 he) ▸ hx

private lemma poly_product_dvd {ι : Type*} [IsDomain B] (x : ι → B) (hi : Function.Injective x)
    (S : Finset ι) (p : B[X]) (h : ∀ i ∈ S, p.eval (x i) = 0) :
    (∏ i ∈ S, (X - C (x i))) ∣ p := by
  induction S using Finset.induction_on generalizing p with
  | empty => simp
  | @insert i S hiS ih =>
    obtain ⟨q, rfl⟩ := (Polynomial.dvd_iff_isRoot.mpr (h i (Finset.mem_insert_self i S)))
    rw [Finset.prod_insert hiS]
    refine mul_dvd_mul_left _ (ih q (fun j hj ↦ ?_))
    have he := h j (Finset.mem_insert_of_mem hj)
    rw [eval_mul, eval_sub, eval_X, eval_C] at he
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (hi.ne (by rintro rfl; contradiction)))

/-- Rescale the variable around one node by the displacement of its closest
neighbour. All coefficients of the rescaled vanishing polynomial are small. -/
private lemma scale_zero {ι : Type*} [Fintype ι] [IsDomain B] (x : ι → B)
    (hi : Function.Injective x) (l : B) (d : ι → B) (hd : ∀ i, d i ∣ l ∧ d i ∣ x i)
    (I : Ideal B) (hI : (∏ i, d i) ∈ I)
    (p : B[X]) (hp : ∀ i, p.eval (x i) = 0) : p.comp (C l * X) ∈ I.map C := by
  obtain ⟨q, rfl⟩ := poly_product_dvd x hi Finset.univ p (fun i _ ↦ hp i)
  let f := compRingHom (C l * X)
  change f _ ∈ _
  rw [map_mul, map_prod]
  apply Ideal.mul_mem_right
  have hh (i : ι) : C (d i) ∣ f (X - C (x i)) := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hd i
    refine ⟨C a * X - C b, ?_⟩
    change (X - C (x i)).comp (C l * X) = _
    rw [sub_comp, X_comp, C_comp, ha, hb, map_mul, map_mul]
    ring
  apply Ideal.mem_of_dvd _ (Finset.prod_dvd_prod_of_dvd (fun i ↦ C (d i)) _ (fun i _ ↦ hh i))
  rw [← map_prod]
  exact Ideal.mem_map_of_mem C hI

variable [IsDomain B] [IsLocalRing B]

omit [IsLocalRing B] in
private lemma min_value [ValuationRing B] {R : Type*} [CommRing R] [AddCommGroup T]
    [Module R T] [Module.Finite R T] [Algebra R B] (d : T →ₗ[R] B) :
    ∃ a, ∀ b, d a ∣ d b := by
  have aux (s : Finset T) : ∃ a : T, ∀ b ∈ s, d a ∣ d b := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert b s _ ih =>
      obtain ⟨a, ha⟩ := ih
      rcases ValuationRing.dvd_total (d a) (d b) with h | h
      · exact ⟨a, fun x hx ↦ (Finset.mem_insert.mp hx).elim (by rintro rfl; exact h) (ha x)⟩
      exact ⟨b, fun x hx ↦ (Finset.mem_insert.mp hx).elim (by rintro rfl; rfl)
        (fun h' ↦ dvd_trans h (ha x h'))⟩
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := R) (M := T))
  obtain ⟨a, ha⟩ := aux s
  refine ⟨a, fun b ↦ ?_⟩
  have hb : b ∈ Submodule.span R (s : Set T) := hs.symm ▸ Submodule.mem_top
  induction hb using Submodule.span_induction with
  | mem x hx => exact ha x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact dvd_add hx hy
  | smul c x _ hx => rw [map_smul, Algebra.smul_def]; exact dvd_mul_of_dvd_right hx _

omit [IsDomain B] in
private lemma half_mul {u : B} (hu : u^2 = 3) {x y : B}
    (hx : x ∈ Ideal.span {u} * maximalIdeal B)
    (hy : y ∈ Ideal.span {u} * maximalIdeal B) :
    x*y ∈ Ideal.span {(3 : B)} * maximalIdeal B := by
  obtain ⟨a, ha, rfl⟩ := Ideal.mem_span_singleton_mul.mp hx
  obtain ⟨b, _, rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
  exact Ideal.mem_span_singleton_mul.mpr ⟨a*b, Ideal.mul_mem_right _ _ ha, by rw [← hu]; ring⟩

private lemma separated_point {u : B} (hu : u^2 = 3) (h3 : (3 : B) ≠ 0)
    (s : T → Finset (T × T)) (d : T → B)
    (h : ∀ a, 3*d a + 3*pairSum s d a + tripleSum s d a = 0)
    (hmin : ∃ a, ∀ b, d a ∣ d b)
    (hc : ∀ a, d a ∈ Ideal.span {u} * maximalIdeal B) : ∀ a, d a = 0 := by
  obtain ⟨a, ha⟩ := hmin
  suffices d a = 0 by intro b; simpa [this] using ha b
  by_contra hn
  let I := Ideal.span {3*d a} * maximalIdeal B
  have hs : 3*pairSum s d a ∈ I := by
    rw [pairSum, Finset.mul_sum]
    refine Ideal.sum_mem _ fun z _ ↦ ?_
    obtain ⟨b, hb⟩ := ha z.1
    have hm := Ideal.mul_le_left (hc z.2)
    exact Ideal.mem_span_singleton_mul.mpr ⟨b*d z.2, Ideal.mul_mem_left _ _ hm, by rw [hb]; ring⟩
  have ht : tripleSum s d a ∈ I := by
    refine Ideal.sum_mem _ fun z _ ↦ ?_
    obtain ⟨b, hb⟩ := ha z.1
    have hh : pairSum s d z.2 ∈ Ideal.span {(3:B)} * maximalIdeal B :=
      Ideal.sum_mem _ fun w _ ↦ half_mul hu (hc w.1) (hc w.2)
    obtain ⟨c, hcm, hce⟩ := Ideal.mem_span_singleton_mul.mp hh
    exact Ideal.mem_span_singleton_mul.mpr ⟨b*c, Ideal.mul_mem_left _ _ hcm, by rw [hb, ← hce]; ring⟩
  have hh : 3*d a ∈ I := by
    rw [show 3*d a = -(3*pairSum s d a + tripleSum s d a) by linear_combination h a]
    exact neg_mem (add_mem hs ht)
  obtain ⟨v, hv, he⟩ := Ideal.mem_span_singleton_mul.mp hh
  have h1 := mul_left_cancel₀ (mul_ne_zero h3 hn) (he.trans (mul_one _).symm)
  exact notMem_maximalIdeal.mpr (h1.symm ▸ isUnit_one) hv

private lemma polynomial_separation {ι : Type*} [Fintype ι] (x : ι → B)
    (hi : Function.Injective x) (i j : ι) (hi0 : x i = 0)
    (d : ι → B) (hd : ∀ k, d k ∣ x j ∧ d k ∣ x k)
    {u : B} (hu : u^2 = 3) (h3 : (3 : B) ≠ 0)
    (hI : (∏ k, d k) ∈ Ideal.span {3*u} * maximalIdeal B)
    (s : T → Finset (T × T)) (f : ι → T → B) (h0 : ∀ a, f i a = 0)
    (hc : ∀ k a, 3*f k a + 3*pairSum s (f k) a + tripleSum s (f k) a = 0)
    (hmin : ∃ a, ∀ b, f j a ∣ f j b)
    (hp : ∀ a, ∃ p : B[X], ∀ k, p.eval (x k) = f k a) : ∀ a, f j a = 0 := by
  let J := Ideal.span {u} * maximalIdeal B
  have hJ (a : B) (ha : a ∈ J) (b : B) (hb : b ∈ J) (c : B) (hc' : c ∈ J) :
      a*b*c ∈ Ideal.span {(3 : B)} * J := by
    obtain ⟨v, _, hv⟩ := Ideal.mem_span_singleton_mul.mp (half_mul hu ha hb)
    exact Ideal.mem_span_singleton_mul.mpr ⟨v*c, Ideal.mul_mem_left _ _ hc', by rw [← hv, mul_assoc]⟩
  choose p h using hp
  let F := compRingHom (C (x j) * X)
  let D (a : T) := F (p a)
  have hzero (a : T) : (D a).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    change eval 0 ((p a).comp _) = _
    rw [eval_comp, eval_mul, eval_X, mul_zero, ← hi0, h, h0, hi0]
  have hI' : (∏ k, d k) ∈ Ideal.span {(3 : B)} * J := by
    rwa [show Ideal.span {(3 : B)} * J = _ from
      (mul_assoc (Ideal.span {(3 : B)}) (Ideal.span {u}) (maximalIdeal B)).symm,
      Ideal.span_singleton_mul_span_singleton]
  have act (a : T) : 3*D a + 3*pairSum s D a + tripleSum s D a ∈
      (Ideal.span {(3 : B)} * J).map C := by
    let R := 3*p a + 3*pairSum s p a + tripleSum s p a
    have hr (k : ι) : R.eval (x k) = 0 := by
      change (evalRingHom (x k)) R = _
      simpa [R, pairSum, tripleSum, eval_finsetSum, h] using hc k a
    have he : F R = 3*D a + 3*pairSum s D a + tripleSum s D a := by
      simp only [R, D, pairSum, tripleSum, map_add, map_mul, map_ofNat, map_sum]
    rw [← he]
    exact scale_zero x hi (x j) d hd _ hI' R hr
  apply separated_point hu h3 s _ (hc j) hmin
  intro a
  have hD : D a ∈ J.map C := Ideal.mem_map_C_iff.mpr fun n ↦ degree_gain J hJ s D hzero h3 act n a
  have he : (D a).eval 1 = f j a := by
    change eval 1 ((p a).comp _) = _
    rw [eval_comp, eval_mul, eval_X, mul_one, eval_C, h]
  rw [← he, (D a).as_sum_range_C_mul_X_pow, eval_finsetSum]
  refine Ideal.sum_mem _ fun l _ ↦ ?_
  rw [eval_mul, eval_C]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_C_iff.mp hD l)
end Cubic

section PolyPoints
open Polynomial IsLocalRing
open scoped Classical
variable {T W B : Type*} [AddCommGroup W] [CommRing B] [IsDomain B]
  [PreValuationRing B]

/-- If all point coordinates interpolate on a set of distinct nodes and
the nodes label distinct actions, the product of the nonzero nodes,
times any one nonzero node, divides three times a square root of three. -/
private lemma point_product {ι : Type} [Fintype ι] [DecidableEq ι] [One ι]
    (x : ι → B) (hi : Function.Injective x) (h0 : x 1 = 0)
    {u : B} (hu : u^2 = 3) (h3 : (3 : B) ≠ 0)
    (e : W → T → B) (he : Expansion e) (hinj : Function.Injective e)
    (hmin : ∀ w, ∃ a, ∀ b, e w a - e 0 a ∣ e w b - e 0 b)
    (ht : ∀ w : W, (3 : ℕ) • w = 0)
    (ha : ∀ j : ι, j ≠ 1 → ∃ v : ι → W, v j ≠ v 1 ∧
      ∀ a, ∃ p : B[X], ∀ i, p.eval (x i) = e (v i) a) :
    ∀ i, i ≠ 1 → (∏ k, if k = 1 then 1 else x k) * x i ∣ 3*u := by
  intro i hi'
  have hs (S : Finset ι) (hS : S.Nonempty) : ∃ j ∈ S, ∀ i ∈ S, x i ∣ x j := by
    induction S using Finset.induction_on with
    | empty => simp at hS
    | @insert a s _ ih =>
      by_cases h : s.Nonempty
      · obtain ⟨b, hb, hb'⟩ := ih h
        rcases ValuationRing.dvd_total (x a) (x b) with h' | h'
        · exact ⟨b, Finset.mem_insert_of_mem hb, fun i hi' ↦
            (Finset.mem_insert.mp hi').elim (by rintro rfl; exact h') (hb' i)⟩
        exact ⟨a, Finset.mem_insert_self _ _, fun i hi' ↦
          (Finset.mem_insert.mp hi').elim (by rintro rfl; rfl) (fun hi'' ↦ (hb' i hi'').trans h')⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨a, by simp, by simp⟩
  obtain ⟨j, hj, hd⟩ := hs (Finset.univ.erase (1 : ι)) ⟨i, by simp [hi']⟩
  let d (k : ι) := if k = 1 then x j else x k
  have eq : (∏ k, d k) = (∏ k, if k = 1 then 1 else x k) * x j := by
    have hh (k : ι) : d k = (if k = 1 then 1 else x k) * (if k = 1 then x j else 1) := by
      by_cases h : k = 1 <;> simp [d,h]
    simp_rw [hh]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' _ 1 (fun _ ↦ x j), if_pos (Finset.mem_univ _)]
  apply dvd_trans (mul_dvd_mul_left _ (hd i (by simp [hi'])))
  rw [← eq]
  by_contra hn
  obtain ⟨a,hdiv⟩ := (ValuationRing.dvd_total _ _).resolve_left hn
  have hbad : (∏ k, d k) ∈ Ideal.span {3*u} * maximalIdeal B :=
    Ideal.mem_span_singleton_mul.mpr ⟨a, by
      by_contra h
      exact hn (((notMem_maximalIdeal.mp h).dvd_mul_right).mp (dvd_of_eq hdiv)), hdiv.symm⟩
  have hd' (i : ι) : d i ∣ x j ∧ d i ∣ x i := by
    by_cases h : i = 1
    · simp [d, h, h0]
    exact ⟨by unfold d; rw [if_neg h]; exact hd i (by simp [h]), by simp [d, h]⟩
  obtain ⟨v, hv, hp⟩ := ha j (Finset.mem_erase.mp hj).1
  choose p hp using hp
  choose s hs using he
  let f (i : ι) (a : T) := e (v i - v 1) a - e 0 a
  have hh (a : T) : ∃ q : B[X], ∀ i, q.eval (x i) = f i a := by
    refine ⟨(∑ z ∈ s a, p z.1 * C (e (-v 1) z.2)) - C (e 0 a), fun i ↦ ?_⟩
    simp only [f, sub_eq_add_neg (v i), hs a (v i) (-v 1), eval_sub, eval_finsetSum,
      eval_mul, hp, eval_C]
  have h := polynomial_separation x hi 1 j h0 d hd' hu h3 hbad s f
    (by simp [f]) (fun i ↦ cubic_identity e s hs _ (ht _)) (hmin _) hh
  exact hv (sub_eq_zero.mp (hinj (funext (fun a ↦ sub_eq_zero.mp (h a)))))
end PolyPoints

section WildSubgroup
open NumberField IsDedekindDomain IsLocalRing Polynomial
open scoped Classical
variable {A G : Type*} [CommRing A] [IsDedekindDomain A] [Group G] [MulSemiringAction G A]
  [FaithfulSMul G A] [Finite G] (P : HeightOneSpectrum A)
  (hp : (3:A) ∈ P.asIdeal) {t : A} (ht : P.intValuation t = WithZero.exp (-1 : ℤ))

include hp ht in
private lemma wild_subgroup :
    ∃ S : Subgroup (P.asIdeal.inertia G), IsPGroup 3 S ∧
      (∀ g : P.asIdeal.inertia G, (∃ n : ℕ, g^(3^n) = 1) → g ∈ S) ∧
      ∀ g : P.asIdeal.inertia G, g ∉ S →
        P.intValuation (g.val • t - t) = WithZero.exp (-1 : ℤ) := by
  let H := P.asIdeal.inertia G
  let S : Subgroup H :=
    { carrier := {g | g.val • t - t ∈ P.asIdeal^2}
      one_mem' := by change (1:G) • t - t ∈ P.asIdeal^2; simp
      mul_mem' := by
        intro g h hg hh
        change g.val • t - t ∈ P.asIdeal^2 at hg
        change h.val • t - t ∈ P.asIdeal^2 at hh
        have h' := inertia_preserves P g.property hh
        rw [smul_sub, ← mul_smul] at h'
        change (g.val*h.val) • t - t ∈ P.asIdeal^2
        simpa using add_mem h' hg
      inv_mem' := by
        intro g hg
        change g.val • t - t ∈ P.asIdeal^2 at hg
        have h' := inertia_preserves P (g⁻¹).property hg
        change (g⁻¹).val • t - t ∈ P.asIdeal^2
        rw [smul_sub, Subgroup.coe_inv, inv_smul_smul] at h'
        simpa using neg_mem h' }
  letI : CharP (A ⧸ P.asIdeal) 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr
    (by rw [← map_natCast (Ideal.Quotient.mk P.asIdeal), Ideal.Quotient.eq_zero_iff_mem]; simpa using hp)
  refine ⟨S, ?_, ?_, fun g hg ↦ (exact_order P (n := 1)).mpr
    ⟨by rw [pow_one]; exact g.property t, hg⟩⟩
  · intro g
    obtain ⟨n,m,hm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := S)).ne' 3 (by decide)
    have hmp : (m : A) ∉ P.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero_iff _ 3]
      exact hm
    have hh : (g^(3^n))^m = 1 := by rw [← pow_mul, ← he]; exact pow_card_eq_one'
    let x := g^(3^n)
    exact ⟨n, Subtype.ext (Subtype.ext (tame_faithful P x.val.property ht x.property hmp
      (congrArg (fun s : S ↦ s.val.val) hh)))⟩
  · rintro g ⟨n,hn⟩
    have ht' := ((exact_order P (n := 1)).mp ht).1
    obtain ⟨a,ha⟩ := leading_coefficient P (n := 1) ht (inertia_preserves P g.property ht')
    have hr := layer_root P g.property ht ha (m := 3^n) (congrArg Subtype.val hn)
    have he : a - 1 ∈ P.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
      apply eq_zero_of_pow_eq_zero (n := 3^n)
      rw [sub_pow_char_pow _ _ _ (p := 3), hr, one_pow, sub_self]
    have hu := Ideal.mul_mem_mul he (show t ∈ P.asIdeal by simpa using ht')
    rw [← sq] at hu
    change g.val • t - t ∈ P.asIdeal^2
    convert add_mem ha hu using 1
    ring
end WildSubgroup

section Gap
open IsLocalRing
open scoped Classical

/-- Each wild element can contribute at most nine if the proposed saving
of ten fails. Tame elements contribute at most the index of inertia. -/
private lemma product_gap {B I : Type*} [CommRing B] [IsDomain B] [IsLocalRing B]
    [Fintype I] [DecidableEq I] [One I] {v d m : ℕ} (hm : Fintype.card I * m = d)
    (hd : 48 ≤ d) (he : 2 ∣ d) (x : I → B) (S : Finset I) (h1 : 1 ∈ S)
    (hs : S.card ≤ m) (h3 : (3:B) ≠ 0) (hu : (3:B) ∈ maximalIdeal B)
    (ht : ∀ i ∉ S, x i ^ d ∣ (3:B)^m)
    (hv : (3:B)^v ∣ (∏ i, if i = 1 then 1 else x i)^d)
    {u : B} (h : u^2 = 3)
    (hb : ∀ i, i ≠ 1 → (∏ k, if k = 1 then 1 else x k)*x i ∣ 3*u) :
    2*v + 20 ≤ 3*d := by
  by_contra! hbad
  have hn : ¬ IsUnit (3:B) := fun h ↦ notMem_maximalIdeal.mpr h hu
  have h9 (i : I) (hi : i ≠ 1) : x i ^ d ∣ (3:B)^9 := by
    have hh : (3:B)^v * x i ^ d ∣ (3*u)^d := (mul_dvd_mul hv (dvd_refl (x i ^ d))).trans (by
      rw [← mul_pow]; exact pow_dvd_pow_of_dvd (hb i hi) d)
    obtain ⟨n,hnd⟩ := he
    have heq : (3*u)^d = (3:B)^(3*n) := by
      rw [hnd, pow_mul, mul_pow, h, ← pow_succ, ← pow_mul]
    rw [heq] at hh
    apply (mul_dvd_mul_iff_left (pow_ne_zero v h3)).mp
    rw [← pow_add]
    exact hh.trans (pow_dvd_pow _ (by omega))
  let z (i : I) := if i = 1 then (3:B)^9 else x i ^ d
  have hv' : (3:B)^(v+9) ∣ ∏ i, z i := by
    have hz (i : I) : z i = (if i = 1 then 1 else x i)^d * (if i = 1 then (3:B)^9 else 1) := by
      by_cases h : i = 1 <;> simp [z,h]
    simp_rw [hz]
    rw [pow_add, Finset.prod_mul_distrib, Finset.prod_pow,
      Finset.prod_ite_eq' _ 1 (fun _ ↦ (3:B)^9), if_pos (Finset.mem_univ _)]
    exact mul_dvd_mul_right hv _
  have hdiv : (∏ i, z i) ∣ ∏ i : I, if i ∈ S then (3:B)^9 else (3:B)^m := by
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    by_cases hi : i = 1
    · simp [z, hi, h1]
    unfold z
    rw [if_neg hi]
    split
    · exact h9 i hi
    exact ht i (by assumption)
  rw [Finset.prod_ite (p := fun i ↦ i ∈ S), Finset.prod_const, Finset.prod_const, ← pow_mul, ← pow_mul, ← pow_add] at hdiv
  have hle := (pow_dvd_pow_iff h3 hn).mp (hv'.trans hdiv)
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ i ∈ S)
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ] at hc hle
  have h20 : 9*S.card ≤ m*S.card + 20 := by
    by_cases h : 9 ≤ m
    · exact le_trans (Nat.mul_le_mul_right _ h) (Nat.le_add_right _ _)
    interval_cases m <;> omega
  nlinarith [congrArg (· * m) hc]
end Gap

section InertiaOrder
open NumberField IsDedekindDomain IsLocalRing Polynomial
open scoped Classical
variable {L : IntermediateField ℚ (AlgebraicClosure ℚ)} [FiniteDimensional ℚ L]
    (P : HeightOneSpectrum (𝓞 L)) {B : Type} [CommRing B] [IsDomain B] [IsLocalRing B]
    (F : 𝓞 L →+* B) (hin : Function.Injective F)
    (hP : ∀ a, a ∈ P.asIdeal ↔ residue B (F a) = 0)
local notation "G" => (L ≃ₐ[ℚ] L)
local notation "H" => P.asIdeal.inertia G

include hin hP in
/-- Interpolate the numerator and the unit denominator of t^e / 3.
Modulo the residue ideal the resulting relation has order exactly e,
while every inertia conjugate supplies a linear factor. -/
private lemma inertia_le_order (hp : (3:𝓞 L) ∈ P.asIdeal)
    {t : 𝓞 L} (ht : P.intValuation t = WithZero.exp (-1 : ℤ))
    {e : ℕ} (he : P.intValuation (3 : 𝓞 L) = WithZero.exp (-(e : ℤ))) :
    Fintype.card H ≤ e := by
  letI := integers_faithful L
  letI : Finite (𝓞 L ⧸ P.asIdeal) := (Ideal.absNorm_ne_zero_iff _).mp
    (mt Ideal.absNorm_eq_zero_iff.mp P.ne_bot)
  have hv : P.valuation L (((t^e : 𝓞 L) : L) / ((3:𝓞 L):L)) ≤ 1 := by
    rw [map_div₀, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
      he, order_pow P (n := 1) ht, mul_one, div_self (WithZero.exp_pos.ne')]
  obtain ⟨a,b,hb⟩ := P.exists_primeCompl_mul_eq_of_integer _ hv
  have hb' : t^e*b.val = (3:𝓞 L)*a := by
    apply RingOfIntegers.ext
    rw [div_mul_eq_mul_div, div_eq_iff (by norm_num : ((3:𝓞 L):L) ≠ 0)] at hb
    simpa [RingOfIntegers.coe_eq_algebraMap, mul_comm] using hb
  let x (i : H) := F (i.val • t - t)
  have hi : Function.Injective x := fun _ _ h ↦ separates_inertia («G» := G) P hp ht
    (sub_left_injective (hin h))
  have poly (z : 𝓞 L) : ∃ f : B[X], ∀ i : H, f.eval (x i) = F (i.val • z) :=
    interpolate_integral P F hP hp ht _ (fun _ ↦ ⟨z,fun _ ↦ by simp⟩)
  obtain ⟨p, hp'⟩ := poly b.val
  obtain ⟨q, hq⟩ := poly a
  have hzero (i : H) : ((X + C (F t))^e * p - C (F 3)*q).eval (x i) = 0 := by
    rw [eval_sub, eval_mul, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_C, hp', hq]
    unfold x
    rw [map_sub, sub_add_cancel, ← map_pow, ← map_mul, ← map_mul, sub_eq_zero]
    apply congrArg F
    simpa only [smul_mul', show i.val • t^e = (i.val • t)^e from
      map_pow (MulSemiringAction.toRingHom G (𝓞 L) i.val) _ _,
      show i.val • (3:𝓞 L) = 3 from map_ofNat (MulSemiringAction.toRingHom G (𝓞 L) i.val) _]
      using congrArg (fun z : 𝓞 L ↦ i.val • z) hb'
  have hh := map_dvd (Polynomial.mapRingHom (residue B))
    (poly_product_dvd x hi Finset.univ _ (fun i _ ↦ hzero i))
  have hr (i : H) : residue B (x i) = 0 := (hP _).mp (i.property t)
  have ht' : t ∈ P.asIdeal := by simpa using ((exact_order P (n := 1)).mp ht).1
  simp only [map_prod, map_sub, map_mul, map_pow, map_add, Polynomial.coe_mapRingHom, Polynomial.map_X,
    Polynomial.map_C, hr, (hP _).mp hp, (hP _).mp ht', map_zero, sub_zero, add_zero, zero_mul,
    Finset.prod_const, Finset.card_univ] at hh
  by_contra! hn
  have hz := Polynomial.X_pow_dvd_iff.mp hh (0+e) (by omega)
  rw [coeff_X_pow_mul, coeff_map, coeff_zero_eq_eval_zero] at hz
  have hs := hp' 1
  have hx : x 1 = 0 := by change F ((1:G) • t - t) = 0; simp
  rw [hx, Subgroup.coe_one, one_smul] at hs
  exact b.property ((hP _).mpr (by rwa [← hs]))
end InertiaOrder

section Sharpen
open NumberField IsDedekindDomain IsLocalRing
open scoped Classical
variable {L : IntermediateField ℚ (AlgebraicClosure ℚ)} [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (P : HeightOneSpectrum (𝓞 L)) {B : Type} [CommRing B] [IsDomain B] [IsLocalRing B]
    (F : 𝓞 L →+* B) (hin : Function.Injective F)
    (hP : ∀ a, a ∈ P.asIdeal ↔ residue B (F a) = 0)
local notation "G" => (L ≃ₐ[ℚ] L)
local notation "H" => P.asIdeal.inertia G

include hin hP in
private lemma sharp_local (hp : (3:𝓞 L) ∈ P.asIdeal)
    {t : 𝓞 L} (ht : P.intValuation t = WithZero.exp (-1 : ℤ))
    (x : H → B) (hx : ∀ i, x i = F (i.val • t - t))
    (h3 : (3:B) ≠ 0) (hu : (3:B) ∈ maximalIdeal B)
    (hv : (3:B)^((absDisc L).factorization 3) ∣
      (∏ i, if i = 1 then 1 else x i)^Module.finrank ℚ L)
    {u : B} (h : u^2 = 3)
    (hb : ∀ i, i ≠ 1 → (∏ k, if k = 1 then 1 else x k)*x i ∣ 3*u)
    (hd : 48 ≤ Module.finrank ℚ L) (he : 2 ∣ Module.finrank ℚ L) (hw : WildSize G) :
    2 * (absDisc L).factorization 3 + 20 ≤ 3 * Module.finrank ℚ L := by
  letI := integers_faithful L
  obtain ⟨S,hs,hs',hs''⟩ := wild_subgroup («G» := G) P hp ht
  have hm : Fintype.card H * (H).index = Module.finrank ℚ L := by
    rw [← Nat.card_eq_fintype_card, Subgroup.card_mul_index, IsGalois.card_aut_eq_finrank]
  let U := Finset.univ.filter fun i : H ↦ i ∈ S
  have hU : U.card ≤ (H).index := by
    rw [show U.card = Nat.card S by rw [Nat.card_eq_fintype_card]; exact
      (Fintype.card_subtype (fun i : H ↦ i ∈ S)).symm]
    exact hw _ S hs hs'
  apply product_gap hm hd he x U (by simp [U]) hU h3 hu _ hv h hb
  intro i hi
  have hi' := hs'' i (by simpa [U] using hi)
  obtain ⟨e,_,he'⟩ := order_at_prime L P Nat.prime_three (by simpa using hp)
  have he'' : P.intValuation (3 : 𝓞 L) = WithZero.exp (-(e : ℤ)) := by simpa using he'
  have hle := inertia_le_order P F hin hP hp ht he''
  have hx' : F ((i.val • t - t)^Fintype.card H) ∣ F 3 := by
    apply transfer_div P F hP (pow_ne_zero _ (fun h0 ↦ ?_))
    · rw [he'', order_pow P (n := 1) hi', mul_one, WithZero.exp_le_exp]
      omega
    rw [h0, map_zero] at hi'
    exact WithZero.exp_pos.ne hi'
  rw [map_pow, map_ofNat, ← hx] at hx'
  rw [← hm, pow_mul]
  exact pow_dvd_pow_of_dvd hx' _
end Sharpen

section WildArithmetic
open NumberField IsDedekindDomain IsLocalRing
open scoped Classical
variable {B : Type} [CommRing B] [IsDomain B]

private lemma bad_product [PreValuationRing B] {v d : ℕ} {a u : B} (hu : u^2 = 3)
    (h3 : (3:B) ≠ 0) (hm : (3:B) ∈ maximalIdeal B) (hv : 3*d < 2*v)
    (hd : (3:B)^v ∣ a^d) : a ∈ Ideal.span {3*u} * maximalIdeal B := by
  have hno : ¬a ∣ 3*u := by
    intro h
    have hh := pow_dvd_pow_of_dvd (hd.trans (pow_dvd_pow_of_dvd h d)) 2
    rw [← pow_mul, pow_right_comm _ d, mul_pow (3 : B), hu, ← pow_succ, ← pow_mul] at hh
    have hx : (3:B)^(3*d+1) ∣ (3:B)^(3*d) :=
      (pow_dvd_pow _ (show 3*d+1 ≤ v*2 by omega)).trans hh
    rw [pow_succ] at hx
    obtain ⟨b,hb⟩ := hx
    have hh' : (1 : B) = 3*b := mul_left_cancel₀ (pow_ne_zero (3*d) h3) (by
      rw [mul_one, ← mul_assoc]; exact hb)
    exact notMem_maximalIdeal.mpr (isUnit_of_dvd_one ⟨b, hh'⟩) hm
  obtain ⟨b,hb⟩ := (ValuationRing.dvd_total a (3*u)).resolve_left hno
  exact Ideal.mem_span_singleton_mul.mpr ⟨b, by
    by_contra hn
    exact hno (((notMem_maximalIdeal.mp hn).dvd_mul_right).mp (dvd_of_eq hb)), hb.symm⟩

variable (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [IsGalois ℚ L]
local notation "G" => (L ≃ₐ[ℚ] L)

omit [IsDomain B] in
private lemma inertia_product [IsLocalRing B] (P : HeightOneSpectrum (𝓞 L)) (F : 𝓞 L →+* B)
    (hP : ∀ a, a ∈ P.asIdeal ↔ residue B (F a) = 0) (t : 𝓞 L)
    (hi : Function.Injective (fun i : P.asIdeal.inertia G ↦ i.val • t)) :
    (3:B)^((absDisc L).factorization 3) ∣
      (∏ i : P.asIdeal.inertia G, if i = 1 then 1 else F (i.val • t - t)) ^
        Module.finrank ℚ L := by
  let H := P.asIdeal.inertia G
  have hx (g : G) : ∃ a : 𝓞 L, (g ∈ H → a = t) ∧ (g ∉ H → g • a - a ∉ P.asIdeal) := by
    by_cases hg : g ∈ H
    · exact ⟨t, fun _ ↦ rfl, fun h ↦ (h hg).elim⟩
    obtain ⟨a,ha⟩ := not_forall.mp (show ¬∀ a : 𝓞 L, g • a - a ∈ P.asIdeal from hg)
    exact ⟨a, fun h ↦ (hg h).elim, fun _ ↦ ha⟩
  choose x hx using hx
  have hne (g : G) (hg : g ≠ 1) : g • x g ≠ x g := by
    by_cases h : g ∈ H
    · rw [(hx g).1 h]
      intro hh
      exact hg (congrArg Subtype.val (hi (a₁ := (⟨g,h⟩ : H)) (a₂ := 1)
        (hh.trans (one_smul G t).symm)))
    exact sub_ne_zero.mp (fun hh ↦ (hx g).2 h (hh.symm ▸ P.asIdeal.zero_mem))
  have hcard : Fintype.card G = Module.finrank ℚ L := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 L) ≃ G :=
    Fintype.equivOfCardEq ((Module.finrank_eq_card_basis (integralBasis L)).symm.trans hcard.symm)
  let D := (Algebra.traceMatrix ℤ (RingOfIntegers.basis L)).det
  let v := (absDisc L).factorization 3
  have hv : 3^v ∣ absDisc L := by
    by_cases hz : absDisc L = 0
    · rw [hz]; exact dvd_zero _
    exact (Nat.prime_three.pow_dvd_iff_le_factorization hz).mpr le_rfl
  have hd : (3:ℤ)^v ∣ D := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using Int.natCast_dvd.mpr hv
  have ha : (3:𝓞 L)^v ∣ (D : 𝓞 L) := by
    simpa using map_dvd (Int.castRingHom (𝓞 L)) hd
  have hb := map_dvd F (ha.trans (disc_dvd_product (RingOfIntegers.basis L) e x hne))
  let y (g : G) := F (if g = 1 then 1 else g • x g - x g)
  rw [map_pow, map_ofNat, map_pow, map_prod, hcard] at hb
  change (3:B)^v ∣ (∏ g, y g)^Module.finrank ℚ L at hb
  rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (fun g ↦ g ∈ H), mul_pow] at hb
  have hunit : IsUnit (∏ g : G with g ∉ H, y g) := by
    apply Finset.prod_induction _ IsUnit (fun _ _ h h' ↦ h.mul h') isUnit_one
    intro g hg
    have hh := (Finset.mem_filter.mp hg).2
    rw [show y g = F (g • x g - x g) by simp [y, show g ≠ 1 from fun h ↦ hh (h.symm ▸ H.one_mem)]]
    exact (residue_ne_zero_iff_isUnit _).mp (mt (hP _).mpr ((hx g).2 hh))
  have h' := (hunit.pow _).dvd_mul_right.mp hb
  rw [Finset.prod_subtype _ (p := fun g ↦ g ∈ H) (by simp)] at h'
  refine h'.trans (dvd_of_eq (congrArg (· ^ Module.finrank ℚ L) (Finset.prod_congr rfl ?_)))
  intro i _
  by_cases hi' : i = 1
  · simp [hi', y]
  simp [y, hi', show i.val ≠ 1 from fun h ↦ hi' (Subtype.ext h), (hx i.val).1 i.property]

end WildArithmetic

section WildField
open NumberField IsLocalRing IsDedekindDomain TensorProduct
open scoped Classical
local notation "v₃" => Nat.prime_three.toHeightOneSpectrumRingOfIntegersRat
local notation "O" => IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v₃
local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v₃
local notation "C₃" => AlgebraicClosure K
local notation "B" => IntegralClosure O C₃
local notation "Δ" => Field.absoluteGaloisGroup K

variable {k W : Type*} [CommRing k] [CharP k 3] [TopologicalSpace k]
  [AddCommGroup W] [Module k W] (τ : GaloisRep ℚ k W)
  (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [IsGalois ℚ L]
  (hL : L.fixingSubgroup = τ.ker)
local notation "G" => (L ≃ₐ[ℚ] L)

include hL in
omit [CharP k 3] [FiniteDimensional ℚ L] in
private lemma moving_point (j : G) (hj : j ≠ 1) :
    ∃ v : G → W, v j ≠ v 1 ∧ ∀ (s : Δ) (g : G), v
      ((Field.absoluteGaloisGroup.map (algebraMap ℚ K) s).restrictNormal L * g) =
      τ.toLocal v₃ s (v g) := by
  have normalClosure (F : Type) [Field F] : Normal F (AlgebraicClosure F) := inferInstance
  letI : Normal ℚ (AlgebraicClosure ℚ) := normalClosure ℚ
  let r : (Γ ℚ) →* G := AlgEquiv.restrictNormalHom L
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := L) (E := AlgebraicClosure ℚ)
  choose l hl using hr
  have hk (s : (Γ ℚ)) : r s = 1 ↔ τ s = 1 := by
    change _ ↔ s ∈ τ.ker
    rw [← hL]
    constructor
    · intro hh x
      have h := AlgEquiv.restrictNormal_commutes s L x
      change algebraMap L (AlgebraicClosure ℚ) (r s x) = _ at h
      rw [hh] at h
      exact h.symm
    · exact fun h ↦ AlgEquiv.ext fun x ↦ Subtype.ext
        ((AlgEquiv.restrictNormal_commutes s L x).trans (h x))
  have he : τ (l j) ≠ 1 := fun h ↦ hj ((hl j).symm.trans ((hk _).mpr h))
  obtain ⟨w,hw⟩ := not_forall.mp (show ¬∀ w, τ (l j) w = w from fun h ↦ he (LinearMap.ext h))
  refine ⟨fun g ↦ τ (l g) w, fun h ↦ hw (h.trans (LinearMap.congr_fun ((hk _).mp (hl 1)) w)), ?_⟩
  intro s g
  let a := Field.absoluteGaloisGroup.map (algebraMap ℚ K) s
  have aux : τ (l (r a * g)) = τ (a * l g) := by
    have hh := (hk ((a * l g)⁻¹ * l (r a * g))).mp (by rw [map_mul, map_inv, hl, map_mul, hl,
      inv_mul_cancel])
    have hm := congrArg (fun u ↦ τ (a * l g) * u) hh
    rwa [← map_mul, mul_inv_cancel_left, mul_one] at hm
  rw [toLocal_rat]
  exact LinearMap.congr_fun (aux.trans (map_mul τ _ _)) w

include hL in
set_option maxHeartbeats 1600000 in
private lemma wild_of_coordinates {T : Type} (e : W → T → B)
    (he : Expansion e) (hinj : Function.Injective e)
    (hg : ∀ (s : Δ) w a, e (τ.toLocal v₃ s w) a = s • e w a)
    (hmin : ∀ w, ∃ a, ∀ b, e w a - e 0 a ∣ e w b - e 0 b) :
    2 * (absDisc L).factorization 3 ≤ 3 * Module.finrank ℚ L ∧
    (48 ≤ Module.finrank ℚ L → 2 ∣ Module.finrank ℚ L → WildSize G →
      2 * (absDisc L).factorization 3 + 20 ≤ 3 * Module.finrank ℚ L) := by
  letI := integers_faithful L
  obtain ⟨P, hp, F, hF, hr, hu, _⟩ := at_adic L Nat.prime_three
  letI : Finite (𝓞 L ⧸ P.asIdeal) := (Ideal.absNorm_ne_zero_iff _).mp
    (mt Ideal.absNorm_eq_zero_iff.mp P.ne_bot)
  let H := P.asIdeal.inertia G
  obtain ⟨t,ht⟩ := P.intValuation_exists_uniformizer
  have ht' := separates_inertia («G» := G) P hp ht
  let x (i : H) := F (i.val • t - t)
  have hi : Function.Injective x := fun i j h ↦ ht' (sub_left_injective (hF h))
  have hx : x 1 = 0 := by change F ((1:G) • t - t) = 0; simp
  have h3 : (3:B) ≠ 0 := by
    intro h
    have := congrArg (algebraMap B C₃) h
    rw [map_ofNat, map_zero] at this
    norm_num at this
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (3 : C₃) (show 0 < 2 by decide)
  let u : B := ⟨a, IsIntegral.of_pow (by decide : 0 < 2) (by
    rw [ha, ← map_ofNat (algebraMap O C₃)]; exact isIntegral_algebraMap)⟩
  have hu' : u^2 = 3 := by
    apply (show Function.Injective (algebraMap B C₃) from fun _ _ h ↦ Subtype.ext h)
    rw [map_pow, map_ofNat]
    exact ha
  have htau (w : W) : (3 : ℕ) • w = 0 := by
    rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k 3, zero_smul]
  have hb : ∀ i, i ≠ 1 → (∏ k, if k = 1 then 1 else x k)*x i ∣ 3*u := by
    apply point_product x hi hx hu' h3 e he hinj hmin htau
    intro j hj
    obtain ⟨v,hv,hv'⟩ := moving_point τ L hL j.val (fun h ↦ hj (Subtype.ext h))
    refine ⟨fun i ↦ v i.val, hv, fun b ↦ ?_⟩
    apply interpolate_integral P F hr hp ht
    intro n
    obtain ⟨z,hz⟩ := hu (fun g ↦ e (v g) b) (by
      intro s g; rw [hv', hg]) n
    exact ⟨z, fun i ↦ hz _ i.property⟩
  have hv := inertia_product L P F hr t ht'
  refine ⟨?_, sharp_local P F hF hr hp ht x (fun _ ↦ rfl) h3 three_in_max hv hu' hb⟩
  by_contra! hbad
  have hi' := bad_product hu' h3 three_in_max hbad hv
  have hdv : (∏ i : H, if i = 1 then 1 else x i) ∣ 3*u := by
    by_cases hn : ∃ i : H, i ≠ 1
    · obtain ⟨i,h⟩ := hn
      exact (dvd_mul_right _ _).trans (hb i h)
    push Not at hn
    rw [Finset.prod_eq_one (fun i _ ↦ if_pos (hn i))]
    exact one_dvd _
  obtain ⟨a,ha,he⟩ := Ideal.mem_span_singleton_mul.mp hi'
  obtain ⟨b,hb⟩ := hdv
  have h0 : 3*u ≠ 0 := mul_ne_zero h3 (fun h ↦ h3 (by rw [← hu', h]; simp))
  have hh : a*b = 1 := mul_left_cancel₀ h0 (by rw [← mul_assoc, he, ← hb, mul_one])
  exact notMem_maximalIdeal.mpr (isUnit_of_dvd_one ⟨b,hh.symm⟩) ha

include hL in
set_option maxHeartbeats 1200000 in
/-- Local exponent bound for a finite Galois field cut out by a flat
representation killed by three. No rank or degree assumption is needed. -/
theorem flat_three_bound (htau : τ.HasFlatProlongationAt v₃) :
    2 * (absDisc L).factorization 3 ≤ 3 * Module.finrank ℚ L ∧
    (48 ≤ Module.finrank ℚ L → 2 ∣ Module.finrank ℚ L → WildSize G →
      2 * (absDisc L).factorization 3 + 20 ≤ 3 * Module.finrank ℚ L) := by
  obtain ⟨T, hG, hHopf, hFlat, hFin, hEt, f, hf⟩ := htau
  let P := K ⊗[O] T →ₐ[K] C₃
  let l : P ≃ W := Equiv.ofBijective (fun p : P ↦ f (Additive.ofMul p)) hf
  let p := l.symm
  let φ (y : W) := ((p y).restrictScalars O).comp
    (Algebra.TensorProduct.includeRight : T →ₐ[O] K ⊗[O] T)
  let e : W → T → B := fun y a ↦ ⟨φ y a, (Algebra.IsIntegral.isIntegral (R := O) a).map (φ y)⟩
  have he (y a) : algebraMap B C₃ (e y a) = p y ((1 : K) ⊗ₜ[O] a) := rfl
  refine wild_of_coordinates τ L hL e ?_ ?_ ?_ ?_
  · intro a
    obtain ⟨s, hs⟩ := Specialization.ev_prod («O» := ↥O) («K» := K) (L := C₃) a
    refine ⟨s, fun y z ↦ ?_⟩
    have hp : p (y+z) = p y * p z := by
      apply l.injective
      rw [l.apply_symm_apply]
      exact (congrArg₂ (· + ·) (l.apply_symm_apply y) (l.apply_symm_apply z)).symm.trans
        (map_add f _ _).symm
    apply (show Function.Injective (algebraMap B C₃) from fun _ _ h ↦ Subtype.ext h)
    simp only [he, hp, map_sum, map_mul]
    exact hs _ _
  · intro y z h
    apply p.injective
    refine Algebra.TensorProduct.ext ?_ ?_
    · ext
    · ext a
      exact congrArg (algebraMap B C₃) (congrFun h a)
  · intro g y a
    have hp : p (τ.toLocal v₃ g y) = g • p y := by
      apply l.injective
      rw [l.apply_symm_apply]
      exact (congrArg (τ.toLocal v₃ g) (l.apply_symm_apply y)).symm.trans
        (map_smul f g _).symm
    apply (show Function.Injective (algebraMap B C₃) from fun _ _ h ↦ Subtype.ext h)
    rw [he, hp]
    rfl

  · intro w
    let d : T →ₗ[O] B :=
      { toFun := fun a ↦ e w a - e 0 a
        map_add' := fun a b ↦ by
          apply (show Function.Injective (algebraMap B C₃) from fun _ _ h ↦ Subtype.ext h)
          simp only [map_add, map_sub]
          change φ w (a+b) - φ 0 (a+b) = φ w a - φ 0 a + (φ w b - φ 0 b)
          rw [map_add, map_add]; ring
        map_smul' := fun c a ↦ by
          apply (show Function.Injective (algebraMap B C₃) from fun _ _ h ↦ Subtype.ext h)
          simp only [RingHom.id_apply, Algebra.smul_def, map_mul, map_sub,
            ← IsScalarTower.algebraMap_apply O B C₃]
          change φ w _ - φ 0 _ = _ * (φ w a - φ 0 a)
          rw [map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, mul_sub] }
    exact min_value d
end WildField

section
universe v
theorem wildSaving : WildSaving.{u,v} := by
  intro k _ _ _ _ W _ _ _ hW τ hirr htau L _ _ hL _ hd he
  exact (flat_three_bound τ L hL htau).2 hd he (wild_size_of_no_line hW τ hirr L hL)
end

/-! ### From the 3-group image to a trivial quotient -/

section Orientation

universe v
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  [TopologicalSpace k] [Module.Finite k V] [Module.Free k V]

omit [Module.Free k V] in
/-- A 3-power image has a nonzero fixed vector on the original space. -/
private lemma fixed_on_kernel [Finite k] [CharP k 3] (hV : Module.rank k V = 2)
    (ρ : GaloisRep ℚ k V) (K : Subgroup (Γ ℚ))
    (h : ∃ n : ℕ, (ρ.ker.comap K.subtype).index = 3 ^ n) :
    ∃ w : V, w ≠ 0 ∧ ∀ g ∈ K, ρ g w = w := by
  let H := ρ.ker.comap K.subtype
  let Q := K ⧸ H
  obtain ⟨n, hn⟩ := h
  have hp : IsPGroup 3 Q := IsPGroup.of_card (n := n) hn
  let φ : K →* Module.End k V :=
    { toFun := fun g ↦ ρ g.val
      map_one' := map_one ρ
      map_mul' := fun g h ↦ map_mul ρ g.val h.val }
  let ψ := QuotientGroup.lift H φ (show H ≤ φ.ker from fun _ h ↦ h)
  obtain ⟨w, hw, hf⟩ := pgroup_fixed hV hp ψ
  exact ⟨w, hw, fun g hg ↦ hf (QuotientGroup.mk' H ⟨g,hg⟩)⟩

omit [TopologicalSpace k] in
/-- Wedge with a nonzero vector w. This gives both the kernel and the
transformation formula, so it works for either character on the line. -/
private lemma wedge_form (hV : Module.rank k V = 2) {w : V} (hw : w ≠ 0) :
    ∃ f : V →ₗ[k] k, Function.Surjective f ∧ LinearMap.ker f = Submodule.span k {w} ∧
      ∀ (A : Module.End k V) (c : k), A w = c • w → ∀ x, c * f (A x) = A.det * f x := by
  let b := Module.finBasisOfFinrankEq k V (n := 2)
    (Module.finrank_eq_of_rank_eq (by simpa using hV))
  let f := b.coord 0 w • b.coord 1 - b.coord 1 w • b.coord 0
  have hne : f ≠ 0 := by
    intro he
    have h₀ := LinearMap.congr_fun he (b 0)
    have h₁ := LinearMap.congr_fun he (b 1)
    simp [f, Module.Basis.coord_apply] at h₀ h₁
    apply hw
    apply b.ext_elem
    intro i
    fin_cases i
    · simpa using h₁
    · simpa using h₀
  refine ⟨f, LinearMap.surjective_iff_ne_zero.mpr hne, ?_, ?_⟩
  · symm
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      simp [f, mul_comm]
    have hd := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr
      (mt LinearMap.ker_eq_top.mp hne))
    rw [finrank_top, show Module.finrank k V = 2 by
      apply Module.finrank_eq_of_rank_eq; simpa using hV] at hd
    rw [finrank_span_singleton hw]
    omega
  · intro A c he x
    have h := b.det_comp A ![w, x]
    simp only [Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, he, map_smul,
      Finsupp.smul_apply, smul_eq_mul] at h
    simp only [f, LinearMap.sub_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
      smul_eq_mul]
    linear_combination h

/-- Wedge with a determinant vector gives an invariant surjective linear form. -/
private lemma quotient_of_det_vector [DiscreteTopology k]
    (hV : Module.rank k V = 2) (ρ : GaloisRep ℚ k V)
    {w : V} (hw : w ≠ 0) (he : ∀ g, ρ g w = ρ.det g • w) :
    ∃ (π : V →ₗ[k] k) (_ : Function.Surjective π),
    ∀ g : Γ ℚ, ∀ v : V, π (ρ g v) = π v := by
  obtain ⟨π, hp, _, h⟩ := wedge_form hV hw
  refine ⟨π, hp, fun g x ↦ ?_⟩
  apply ((Group.isUnit g).map ρ.det).mul_left_cancel
  exact h (ρ g) _ (he g) x

/-- If w is fixed globally, the quotient by its span has character det.
In particular every difference with the determinant action is fixed globally. -/
private lemma fixed_defect [DiscreteTopology k] (hV : Module.rank k V = 2) (ρ : GaloisRep ℚ k V)
    {w : V} (hw : w ≠ 0) (hf : ∀ g, ρ g w = w) (g : Γ ℚ) (x : V) :
    ∀ h : Γ ℚ, ρ h (ρ g x - ρ.det g • x) = ρ g x - ρ.det g • x := by
  obtain ⟨f, _, hker, he⟩ := wedge_form hV hw
  have hy : ρ g x - ρ.det g • x ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero]
    simpa only [one_mul, smul_eq_mul] using! he (ρ g) 1 (by rw [one_smul, hf]) x
  rw [hker, Submodule.mem_span_singleton] at hy
  obtain ⟨c, hc⟩ := hy
  intro h
  rw [← hc, map_smul, hf]

variable [Finite k] [Algebra ℤ_[3] k] [DiscreteTopology k]
  {hV : Module.rank k V = 2} {ρ : GaloisRep ℚ k V}

/-- If x is fixed by the kernel in H, then s x − x transforms by the determinant
on H for any s in the other coset. Apply this both globally and on inertia. -/
private lemma sign_difference [CharP k 3]
    (hρ : IsHardlyRamified (show Odd 3 by decide) hV ρ)
    (H : Subgroup (Γ ℚ)) {s : Γ ℚ} (hs : s ∈ H) (hs' : s ∉ cycloUnitsThree.ker)
    (x : V) (hx : ∀ g ∈ H, g ∈ cycloUnitsThree.ker → ρ g x = x) :
    ∀ g ∈ H, ρ g (ρ s x - x) = ρ.det g • (ρ s x - x) := by
  letI : Algebra (ZMod 3) k := (ZMod.castHom (dvd_refl 3) k).toAlgebra
  have same (g : Γ ℚ) (hg : g ∈ H) (hg' : g ∉ cycloUnitsThree.ker) : ρ g x = ρ s x := by
    have h : s⁻¹ * g ∈ cycloUnitsThree.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, Units.ext ((cyclo_neg g hg').trans (cyclo_neg s hs').symm),
        inv_mul_cancel]
    have he := congrArg (ρ s) (hx _ (H.mul_mem (H.inv_mem hs) hg) h)
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at he
  intro g hg
  rw [map_sub, ← Module.End.mul_apply, ← map_mul, det_mod_three hρ]
  by_cases h : g ∈ cycloUnitsThree.ker
  · have he : g*s ∉ cycloUnitsThree.ker := fun hgs ↦
      hs' ((cycloUnitsThree.ker.mul_mem_cancel_left h).mp hgs)
    rw [same _ (H.mul_mem hg hs) he, hx g hg h,
      show cycloModThree g = 1 from congrArg Units.val (MonoidHom.mem_ker.mp h), map_one, one_smul]
  have he := outside_product h hs'
  rw [hx _ (H.mul_mem hg hs) he, same g hg h, cyclo_neg g h, map_neg, map_one, neg_one_smul, neg_sub]

private def inertiaSubgroup {p : ℕ} (hp : p.Prime) : Subgroup (Γ ℚ) where
  carrier := inertiaImage hp
  one_mem' := ⟨1, one_mem _, map_one _⟩
  mul_mem' := by
    rintro _ _ ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩
    exact ⟨σ * τ, mul_mem hσ hτ, map_mul _ _ _⟩
  inv_mem' := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨σ⁻¹, inv_mem hσ, map_inv _ _⟩

local notation "v₃" => Nat.prime_three.toHeightOneSpectrumRingOfIntegersRat

omit [Finite k] in
/-- A rational point arising as an inertia difference must vanish. -/
private lemma no_fixed_difference [CharP k 3]
    (hρ : IsHardlyRamified (show Odd 3 by decide) hV ρ)
    {g : Γ ℚ} (hg : g ∈ inertiaImage Nat.prime_three) (x : V)
    (hx : ∀ h, ρ h (ρ g x - x) = ρ g x - x) : ρ g x = x := by
  obtain ⟨σ, hσ, rfl⟩ := hg
  obtain ⟨A, _, _, _, _, _, f, hf⟩ := model_at_three ρ hρ.isFlat
  have h3 (y : V) : y + y + y = 0 := by
    have hz : (3 : ℕ) • y = 0 := by
      rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k 3, zero_smul]
    simpa only [succ_nsmul, one_smul] using hz
  rw [← toLocal_rat, ← sub_eq_zero]
  apply Specialization.diff_zero three_uniformizer f hf h3 σ hσ x
  intro τ
  change ρ.toLocal v₃ τ (ρ.toLocal v₃ σ x - x) = ρ.toLocal v₃ σ x - x
  rw [toLocal_rat, toLocal_rat]
  exact hx _

/-- In the presence of a fixed vector the determinant defect is a cocycle
valued in a trivial line. An inertia eigenvector can then be used globally. -/
private lemma extend_from_inertia [CharP k 3]
    (hρ : IsHardlyRamified (show Odd 3 by decide) hV ρ)
    (hb : SmallFieldBounds) {w : V} (hw : w ≠ 0) (hf : ∀ g, ρ g w = w)
    (z : V) (hz : ∀ g ∈ inertiaImage Nat.prime_three, ρ g z = ρ.det g • z) :
    ∀ g, ρ g z = ρ.det g • z := by
  letI : Algebra (ZMod 3) k := (ZMod.castHom (dvd_refl 3) k).toAlgebra
  have hv : ScalarVanishing (fun h ↦ ρ.det h) oddInertia := by
    simp_rw [det_mod_three hρ]
    exact scalarVanishing_map (scalarVanishing_of_small_fields hb
      (χ := cycloModThree) (fun _ h ↦ congrArg Units.val (MonoidHom.mem_ker.mp h)))
  let d := fun g ↦ ρ g z - ρ.det g • z
  have hd (g h : Γ ℚ) : d (g*h) = d h + ρ.det h • d g := by
    have he := fixed_defect hV ρ hw hf h z g
    rw [map_sub, map_smul, ← Module.End.mul_apply, ← map_mul] at he
    unfold d
    rw [map_mul ρ.det, mul_comm (ρ.det g), mul_smul, smul_sub, ← he]
    abel
  intro g
  apply sub_eq_zero.mp
  by_contra h
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero k h
  apply hl
  refine hv (fun h ↦ l (d h)) ?_ ?_ ?_ g
  · exact (locally_constant ρ).comp (fun T ↦ l (T z - LinearMap.det T • z))
  · rintro u ⟨p, hp, hp2, hu⟩
    suffices d u = 0 by rw [this, map_zero]
    by_cases hp3 : p = 3
    · subst p
      exact sub_eq_zero.mpr (hz u hu)
    obtain ⟨σ, hσ, rfl⟩ := hu
    have h1 : ρ.toLocal hp.toHeightOneSpectrumRingOfIntegersRat σ = 1 :=
      (hρ.isUnramified p hp ⟨hp2,hp3⟩).localInertiaGroup_le hσ
    rw [toLocal_rat] at h1
    change ρ _ z - LinearMap.det (ρ _) • z = 0
    rw [h1, map_one, one_smul, Module.End.one_apply, sub_self]
  · intro a b
    rw [hd, map_add, map_smul, smul_eq_mul]

/-- The fixed vector either gives a determinant vector by subtraction,
or is globally fixed. In the second case take an inertia difference instead. -/
lemma invariant_quotient (hρ : IsHardlyRamified (show Odd 3 by decide) hV ρ) :
    ∃ (π : V →ₗ[k] k) (_ : Function.Surjective π),
    ∀ g : Γ ℚ, ∀ v : V, π (ρ g v) = π v := by
  letI := char_three k
  have hl := lower_of_packing ballAverage
  have hb := smallFieldBounds_of_discriminants tameDiscriminant hl
  have hm : LargeResidualExclusion.{u,v} :=
    largeResidual_of_discriminants tameDiscriminant hl wildSaving
  obtain ⟨w, hw, hfix⟩ := fixed_on_kernel hV ρ _ (residual_index_of_degree hρ hb hm)
  obtain ⟨s, hs, hs'⟩ := cyclo_nontrivial_inertia
  have hs1 : ρ s ≠ 1 := fun h ↦ hs' (kernel_le_cyclo hρ h)
  by_cases hsw : ρ s w = w
  · have hf (g : Γ ℚ) : ρ g w = w := by
      by_cases h : g ∈ cycloUnitsThree.ker
      · exact hfix g h
      have hmem := outside_product h hs'
      have hh := hfix _ hmem
      rwa [map_mul, Module.End.mul_apply, hsw] at hh
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hs1
    have hi (g : Γ ℚ) (hg : g ∈ inertiaSubgroup Nat.prime_three)
        (hk : g ∈ cycloUnitsThree.ker) : ρ g x = x := by
      apply no_fixed_difference hρ hg x
      have h := fixed_defect hV ρ hw hf g x
      rw [show ρ.det g = 1 from det_on_kernel hρ _ hk, one_smul] at h
      exact h
    have hz := sign_difference hρ (inertiaSubgroup Nat.prime_three) hs hs' x hi
    exact quotient_of_det_vector hV ρ (sub_ne_zero.mpr hx)
      (extend_from_inertia hρ hb hw hf _ hz)
  exact quotient_of_det_vector hV ρ (sub_ne_zero.mpr hsw)
    (fun g ↦ sign_difference hρ ⊤ (s := s) trivial hs' w (fun a _ ↦ hfix a) g trivial)

end Orientation

end ModThree

/-- A mod 3 hardly ramified representation is an extension of trivial by cyclo -/
-- Probably `Field k` can be replaced with `(3 : k) = 0`
theorem mod_three {k : Type u} [Finite k] [Field k] [Algebra ℤ_[3] k] --
    [TopologicalSpace k] [DiscreteTopology k]
    (V : Type*) [AddCommGroup V] [Module k V] [Module.Finite k V] [Module.Free k V]
    (hV : Module.rank k V = 2) {ρ : GaloisRep ℚ k V}
    (hρ : IsHardlyRamified (show Odd 3 by decide) hV ρ) :
    ∃ (π : V →ₗ[k] k) (_ : Function.Surjective π),
    ∀ g : Γ ℚ, ∀ v : V, π (ρ g v) = π v := by
  exact ModThree.invariant_quotient hρ

end GaloisRepresentation.IsHardlyRamified
