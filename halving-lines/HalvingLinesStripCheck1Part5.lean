module

public import HalvingLinesStripData1

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate1_chunk40 : stripCertificateChunkCheck30 1 stripCertificate1 10240 = true := by
  decide +kernel

theorem stripCertificate1_chunk41 : stripCertificateChunkCheck30 1 stripCertificate1 10496 = true := by
  decide +kernel

theorem stripCertificate1_chunk42 : stripCertificateChunkCheck30 1 stripCertificate1 10752 = true := by
  decide +kernel

theorem stripCertificate1_chunk43 : stripCertificateChunkCheck30 1 stripCertificate1 11008 = true := by
  decide +kernel

theorem stripCertificate1_chunk44 : stripCertificateChunkCheck30 1 stripCertificate1 11264 = true := by
  decide +kernel

theorem stripCertificate1_chunk45 : stripCertificateChunkCheck30 1 stripCertificate1 11520 = true := by
  decide +kernel

theorem stripCertificate1_chunk46 : stripCertificateChunkCheck30 1 stripCertificate1 11776 = true := by
  decide +kernel

theorem stripCertificate1_chunk47 : stripCertificateChunkCheck30 1 stripCertificate1 12032 = true := by
  decide +kernel

end HalvingLines
