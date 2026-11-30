"""Oriented motion through a binary fraction bar.

The labels describe a relation, not an immutable particle bit. A quarter
turn moves the denominator up and flips the old numerator below the bar.
"""
CONTACTS = ('11', '00', '10', '01')
MOTIONS = {'11': '<->', '00': '>-<', '10': '->', '01': '<-'}


def turn_over(contact):
    if contact not in CONTACTS:
        raise ValueError('A contact contains two ordered binary sides')
    first, second = contact
    return second + ('0' if first == '1' else '1')


def contact_ports(signature):
    """Read actual changes of contact type around an owned closed word."""
    types = tuple(CONTACTS.index(''.join(map(str, pair))) for pair in signature)
    return tuple((a, b) for a, b in zip(types, types[1:] + types[:1]) if a != b)
